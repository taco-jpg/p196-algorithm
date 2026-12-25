import P196.Direct196Overflow.AZeroBinaryTailForcing

/-!
Two consecutive original columns for the saved L15 family.
The middle state function is shared by both columns. Every row retains
the original Transition, including the coefficient bound, started guard,
high-port equation and full nextState identity.
These are local necessary conditions. The fixed continuations below do
not assert a complete admissible word, an accepting centre or an orbit.
-/
namespace Direct196Overflow.AZeroBinaryTailTwoColumn
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroBinaryTailForcing
set_option autoImplicit false
set_option Elab.async false

/-- Rows are R/P/L/K/J/I/H/G/F/E, in that order. -/
def FifteenFamily (s : Nat → State) : Prop :=
  ((s 0).overflow = 1 ∧
    (((s 0).low = 0 ∧ (s 0).high = 0 ∧ (s 0).delay.toNat = 5) ∨
     ((s 0).low = 1 ∧ (s 0).high = 0 ∧ (s 0).delay.toNat = 4) ∨
     ((s 0).low = 1 ∧ (s 0).high = 1 ∧ (s 0).delay.toNat = 5))) ∧
  ((s 1).overflow = 1 ∧ (s 1).low = 1 ∧ (s 1).high = 0 ∧
    (s 1).delay.toNat = 9) ∧
  ((s 2).overflow = 0 ∧ (s 2).low = 0 ∧ (s 2).high = 1) ∧
  ((s 3).overflow = 0 ∧ (s 3).low = 0 ∧ (s 3).high = 1) ∧
  ((s 4).overflow = 0 ∧ (s 4).low = 1 ∧ (s 4).high = 0) ∧
  ((s 5).overflow = 0 ∧ (s 5).low = 0 ∧ (s 5).high = 0) ∧
  ((s 6).overflow = 1 ∧ (s 6).low = 0 ∧ (s 6).high = 0 ∧
    (s 6).delay.toNat = 9) ∧
  ((s 7).overflow = 0 ∧ (s 7).low = 1 ∧ (s 7).high = 1) ∧
  ((s 8).overflow = 1 ∧ (s 8).low = 1 ∧ (s 8).high = 1 ∧
    (s 8).delay.toNat = 0) ∧
  ((s 9).overflow = 0 ∧ (s 9).low = 0 ∧ (s 9).high = 0)

instance (s : Nat → State) : Decidable (FifteenFamily s) := by
  unfold FifteenFamily
  infer_instance

private theorem next_low (s t : State) (q : Nat)
    (ht : Transition s q t) : t.low = (q + s.low) / 10 := by
  exact congrArg (fun z : State => z.low) ht.2.2.2.2

private theorem next_overflow (s t : State) (q : Nat)
    (ht : Transition s q t) : t.overflow = s.overflow := by
  have hx := congrArg (fun z : State => z.overflow) ht.2.2.2.2
  simpa only [nextState] using hx

private theorem next_delay (s t : State) (q : Nat)
    (ht : Transition s q t) (hg : s.overflow = 1) :
    t.delay.toNat = (q + t.high) % 10 := by
  have h := congrArg (fun z : State => z.delay.toNat) ht.2.2.2.2
  simpa [nextState,hg] using h

private theorem no_growth_account (s t : State) (q c : Nat)
    (ht : Transition s q t) (he : emit s q t.high = c)
    (hg : s.overflow = 0) :
    c + 10*t.low + 10*s.high = 2*q + s.low + t.high := by
  have hl := next_low s t q ht
  have hh := ht.2.2.2.1
  have hm0 := Nat.mod_add_div (q+s.low) 10
  have hm1 := Nat.mod_add_div (q+t.high) 10
  rw [← hl] at hm0
  rw [hh] at hm1
  have hc : c = (q+s.low)%10 + (q+t.high)%10 := by
    simpa only [emit,hg,if_true] using he.symm
  omega

private theorem growth_account (s t : State) (q c : Nat)
    (ht : Transition s q t) (he : emit s q t.high = c)
    (hg : s.overflow = 1) :
    c + 10*t.low = q + s.low + s.delay.toNat := by
  have hl := next_low s t q ht
  have hm := Nat.mod_add_div (q+s.low) 10
  rw [← hl] at hm
  have hc : c = (q+s.low)%10 + s.delay.toNat := by
    simpa only [emit,hg,Nat.one_ne_zero,if_false] using he.symm
  omega

private structure FirstProfile (t : Nat → State) (a : Nat → Nat)
    (z : Nat) : Prop where
  pInput : a 1 = 5
  lInput : a 2 = 15
  kInput : a 3 = 10
  jInput : a 4 = z
  iInput : a 5 = 2+z
  hInput : a 6 = 5+2*z
  gInput : a 7 = 14+2*z
  fInput : a 8 = 9+5*z
  eInput : a 9 = 5*z
  lHigh : (t 2).high = 0
  kHigh : (t 3).high = z
  jHigh : (t 4).high + z = 1
  iHigh : (t 5).high = 1
  gHigh : (t 7).high = z
  eHigh : (t 9).high = z

private theorem first_profile
    (s t : Nat → State) (a : Nat → Nat) (z : Nat) (hz : z ≤ 1)
    (ht : ∀ r, r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (hp : FifteenFamily s) (hd : a 10 = 11*z) :
    FirstProfile t a z := by
  have hP := hp.2.1
  have hL := hp.2.2.1
  have hK := hp.2.2.2.1
  have hJ := hp.2.2.2.2.1
  have hI := hp.2.2.2.2.2.1
  have hH := hp.2.2.2.2.2.2.1
  have hG := hp.2.2.2.2.2.2.2.1
  have hF := hp.2.2.2.2.2.2.2.2.1
  have hE := hp.2.2.2.2.2.2.2.2.2
  have ha2 : a 2 = 15 := by
    have h := binary_tail_double_high_forces_fifteen
      (fun r => s (r+2)) (fun r => t (r+2)) (fun r => a (r+2))
      (by intro r hr; exact ht (r+2) (by omega))
      (by
        intro r hr
        simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
          using he (r+2) (by omega))
      hL hK hJ hI hH hG hF hE (by
        change a 10 = 0 ∨ a 10 = 11
        omega)
    simpa only [Nat.reduceAdd] using h
  rcases hP with ⟨pg,pl,ph,pd⟩
  rcases hL with ⟨lg,ll,lh⟩
  rcases hK with ⟨kg,kl,kh⟩
  rcases hJ with ⟨jg,jl,jh⟩
  rcases hI with ⟨ig,il,ih⟩
  rcases hH with ⟨hg,hl,hh,hdly⟩
  rcases hG with ⟨gg,gl,gh⟩
  rcases hF with ⟨fg,fl,fh,fd⟩
  rcases hE with ⟨eg,el,eh⟩
  have heq : a 9 = 5*z ∧ (t 9).high = z := by
    have hb := (ht 9 (by decide)).2.2.1
    have hq := (ht 9 (by decide)).1
    have hhq := (ht 9 (by decide)).2.2.2.1
    have hlq := next_low (s 9) (t 9) (a 9) (ht 9 (by decide))
    have hacc := no_growth_account (s 9) (t 9) (a 9) (a 10)
      (ht 9 (by decide)) (he 9 (by decide)) eg
    simp only [el,eh,Nat.add_zero] at hhq hlq hacc
    have hsmall : a 9 < 10 := by omega
    have hzero : (t 9).low = 0 := by
      simpa only [Nat.div_eq_of_lt hsmall] using hlq
    rw [hzero] at hacc
    rcases (show z = 0 ∨ z = 1 by omega) with hz0 | hz1
    · subst z
      constructor <;> omega
    · subst z
      constructor <;> omega
  rcases heq with ⟨ha9,hb9⟩
  have ha8 : a 8 = 9+5*z := by
    have hb := (ht 8 (by decide)).2.2.1
    have hq := (ht 8 (by decide)).1
    have hhq := (ht 8 (by decide)).2.2.2.1
    have hlq := next_low (s 8) (t 8) (a 8) (ht 8 (by decide))
    have hacc := growth_account (s 8) (t 8) (a 8) (a 9)
      (ht 8 (by decide)) (he 8 (by decide)) fg
    omega
  have hgq : a 7 = 14+2*z ∧ (t 7).high = z := by
    have hb := (ht 7 (by decide)).2.2.1
    have hq := (ht 7 (by decide)).1
    have hhq := (ht 7 (by decide)).2.2.2.1
    have hlq := next_low (s 7) (t 7) (a 7) (ht 7 (by decide))
    have hacc := no_growth_account (s 7) (t 7) (a 7) (a 8)
      (ht 7 (by decide)) (he 7 (by decide)) gg
    simp only [gl,gh] at hhq hlq hacc
    have hlarge : 9 ≤ a 7 := by omega
    have hdiv : (a 7+1)/10 = 1 := by omega
    have hlow : (t 7).low = 1 := hlq.trans hdiv
    rw [hlow] at hacc
    rcases (show z = 0 ∨ z = 1 by omega) with hz0 | hz1
    · subst z
      constructor <;> omega
    · subst z
      constructor <;> omega
  rcases hgq with ⟨ha7,hb7⟩
  have ha6 : a 6 = 5+2*z := by
    have hb := (ht 6 (by decide)).2.2.1
    have hq := (ht 6 (by decide)).1
    have hhq := (ht 6 (by decide)).2.2.2.1
    have hlq := next_low (s 6) (t 6) (a 6) (ht 6 (by decide))
    have hacc := growth_account (s 6) (t 6) (a 6) (a 7)
      (ht 6 (by decide)) (he 6 (by decide)) hg
    omega
  have hiq : a 5 = 2+z ∧ (t 5).high = 1 := by
    have hb := (ht 5 (by decide)).2.2.1
    have hq := (ht 5 (by decide)).1
    have hhq := (ht 5 (by decide)).2.2.2.1
    have hlq := next_low (s 5) (t 5) (a 5) (ht 5 (by decide))
    have hacc := no_growth_account (s 5) (t 5) (a 5) (a 6)
      (ht 5 (by decide)) (he 5 (by decide)) ig
    omega
  rcases hiq with ⟨ha5,hb5⟩
  have hjq : a 4 = z ∧ (t 4).high + z = 1 := by
    have hb := (ht 4 (by decide)).2.2.1
    have hq := (ht 4 (by decide)).1
    have hhq := (ht 4 (by decide)).2.2.2.1
    have hlq := next_low (s 4) (t 4) (a 4) (ht 4 (by decide))
    have hacc := no_growth_account (s 4) (t 4) (a 4) (a 5)
      (ht 4 (by decide)) (he 4 (by decide)) jg
    omega
  rcases hjq with ⟨ha4,hb4⟩
  have hkq : a 3 = 10 ∧ (t 3).high = z := by
    have hb := (ht 3 (by decide)).2.2.1
    have hq := (ht 3 (by decide)).1
    have hhq := (ht 3 (by decide)).2.2.2.1
    have hlq := next_low (s 3) (t 3) (a 3) (ht 3 (by decide))
    have hacc := no_growth_account (s 3) (t 3) (a 3) (a 4)
      (ht 3 (by decide)) (he 3 (by decide)) kg
    omega
  rcases hkq with ⟨ha3,hb3⟩
  have hb2 : (t 2).high = 0 := by
    have hb := (ht 2 (by decide)).2.2.1
    have hq := (ht 2 (by decide)).1
    have hhq := (ht 2 (by decide)).2.2.2.1
    have hlq := next_low (s 2) (t 2) (a 2) (ht 2 (by decide))
    have hacc := no_growth_account (s 2) (t 2) (a 2) (a 3)
      (ht 2 (by decide)) (he 2 (by decide)) lg
    omega
  have ha1 : a 1 = 5 := by
    have hb := (ht 1 (by decide)).2.2.1
    have hq := (ht 1 (by decide)).1
    have hhq := (ht 1 (by decide)).2.2.2.1
    have hlq := next_low (s 1) (t 1) (a 1) (ht 1 (by decide))
    have hacc := growth_account (s 1) (t 1) (a 1) (a 2)
      (ht 1 (by decide)) (he 1 (by decide)) pg
    omega
  exact ⟨ha1,ha2,ha3,ha4,ha5,ha6,ha7,ha8,ha9,
    hb2,hb3,hb4,hb5,hb7,hb9⟩

private theorem one_zero_large_small (s t : State) (q c : Nat)
    (ht : Transition s q t) (he : emit s q t.high = c)
    (hp : s.overflow = 0 ∧ s.low = 1 ∧ s.high = 0)
    (hq5 : 5 ≤ q) (hc9 : c ≤ 9) : q = 9 ∧ c = 9 := by
  rcases hp with ⟨hg,hl,hh⟩
  have hb := ht.2.2.1
  have hq := ht.1
  have hquot := ht.2.2.2.1
  have hlo := next_low s t q ht
  have hacc := no_growth_account s t q c ht he hg
  omega

private theorem no_growth_nine_image (s t : State) (q c : Nat)
    (ht : Transition s q t) (he : emit s q t.high = c)
    (hg : s.overflow = 0) (_hl : s.low ≤ 1) (hh : s.high ≤ 1)
    (hs : s.low + s.high = 1) (hq : q = 9) : c = 9 := by
  have hb := ht.2.2.1
  have hquot := ht.2.2.2.1
  have hlo := next_low s t q ht
  have hacc := no_growth_account s t q c ht he hg
  have hcases : s.low = 0 ∨ s.low = 1 := by omega
  rcases hcases with hzero | hone
  · have hhigh : s.high = 1 := by omega
    simp only [hq,hzero,hhigh,Nat.reduceAdd,Nat.reduceDiv] at hquot hlo hacc
    omega
  · have hhigh : s.high = 0 := by omega
    simp only [hq,hone,hhigh,Nat.reduceAdd,Nat.reduceDiv] at hquot hlo hacc
    omega

private theorem zero_has_no_second_column
    (s t u : Nat → State) (a b : Nat → Nat)
    (ht : ∀ r, r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (hu : ∀ r, r < 10 → Transition (t r) (b r) (u r))
    (hf : ∀ r, r < 10 → emit (t r) (b r) (u r).high = b (r+1))
    (hp : FifteenFamily s) (hd : a 10 = 0) : False := by
  have pr := first_profile s t a 0 (by decide) ht he hp (by simpa using hd)
  have hP := hp.2.1
  have hL := hp.2.2.1
  have hK := hp.2.2.2.1
  have hJ := hp.2.2.2.2.1
  have hI := hp.2.2.2.2.2.1
  have hH := hp.2.2.2.2.2.2.1
  have tPg : (t 1).overflow = 1 :=
    (next_overflow (s 1) (t 1) (a 1) (ht 1 (by decide))).trans hP.1
  have tPd : 5 ≤ (t 1).delay.toNat := by
    have hb := (ht 1 (by decide)).2.2.1
    have h := next_delay (s 1) (t 1) (a 1) (ht 1 (by decide)) hP.1
    rw [pr.pInput,Nat.mod_eq_of_lt (by omega : 5+(t 1).high < 10)] at h
    omega
  have tL : (t 2).overflow = 0 ∧ (t 2).low = 1 ∧ (t 2).high = 0 := by
    refine ⟨(next_overflow (s 2) (t 2) (a 2) (ht 2 (by decide))).trans hL.1,
      ?_,pr.lHigh⟩
    simpa only [pr.lInput,hL.2.1,Nat.reduceAdd,Nat.reduceDiv]
      using next_low (s 2) (t 2) (a 2) (ht 2 (by decide))
  have tK : (t 3).overflow = 0 ∧ (t 3).low = 1 ∧ (t 3).high = 0 := by
    refine ⟨(next_overflow (s 3) (t 3) (a 3) (ht 3 (by decide))).trans hK.1,
      ?_,pr.kHigh⟩
    simpa only [pr.kInput,hK.2.1,Nat.reduceAdd,Nat.reduceDiv]
      using next_low (s 3) (t 3) (a 3) (ht 3 (by decide))
  have tJ : (t 4).overflow = 0 ∧ (t 4).low = 0 ∧ (t 4).high = 1 := by
    refine ⟨(next_overflow (s 4) (t 4) (a 4) (ht 4 (by decide))).trans hJ.1,
      ?_,by simpa only [Nat.add_zero] using pr.jHigh⟩
    simpa only [pr.jInput,hJ.2.1,Nat.reduceAdd,Nat.reduceDiv]
      using next_low (s 4) (t 4) (a 4) (ht 4 (by decide))
  have tI : (t 5).overflow = 0 ∧ (t 5).low = 0 ∧ (t 5).high = 1 := by
    refine ⟨(next_overflow (s 5) (t 5) (a 5) (ht 5 (by decide))).trans hI.1,
      ?_,pr.iHigh⟩
    simpa only [pr.iInput,hI.2.1,Nat.reduceAdd,Nat.reduceDiv]
      using next_low (s 5) (t 5) (a 5) (ht 5 (by decide))
  have tHg : (t 6).overflow = 1 :=
    (next_overflow (s 6) (t 6) (a 6) (ht 6 (by decide))).trans hH.1
  have tHl : (t 6).low = 0 := by
    simpa only [pr.hInput,hH.2.1,Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv]
      using next_low (s 6) (t 6) (a 6) (ht 6 (by decide))
  have tHd : 5 ≤ (t 6).delay.toNat := by
    have hb := (ht 6 (by decide)).2.2.1
    have ha6 : a 6 = 5 := by simpa only [Nat.reduceMul,Nat.reduceAdd] using pr.hInput
    have h := next_delay (s 6) (t 6) (a 6) (ht 6 (by decide)) hH.1
    rw [ha6,Nat.mod_eq_of_lt (by omega : 5+(t 6).high < 10)] at h
    omega
  have hb2 : 5 ≤ b 2 := by
    have h : b 2 = (b 1+(t 1).low)%10 + (t 1).delay.toNat := by
      simpa only [emit,tPg,Nat.one_ne_zero,if_false,Nat.reduceAdd]
        using (hf 1 (by decide)).symm
    omega
  have hb3le : b 3 ≤ 9 := by
    have h := (hu 3 (by decide)).2.2.2.1
    rw [tK.2.2] at h
    omega
  have hb3 : b 3 = 9 :=
    (one_zero_large_small (t 2) (u 2) (b 2) (b 3)
      (hu 2 (by decide)) (hf 2 (by decide)) tL hb2 hb3le).2
  have hb4 : b 4 = 9 := no_growth_nine_image (t 3) (u 3) (b 3) (b 4)
    (hu 3 (by decide)) (hf 3 (by decide)) tK.1
    (by simpa only [tK.2.1] using (Nat.le_refl 1))
    (by simpa only [tK.2.2] using (show 0 ≤ 1 by decide))
    (by rw [tK.2.1,tK.2.2]) hb3
  have hb5 : b 5 = 9 := no_growth_nine_image (t 4) (u 4) (b 4) (b 5)
    (hu 4 (by decide)) (hf 4 (by decide)) tJ.1
    (by simpa only [tJ.2.1] using (show 0 ≤ 1 by decide))
    (by simpa only [tJ.2.2] using (Nat.le_refl 1))
    (by rw [tJ.2.1,tJ.2.2]) hb4
  have hb6 : b 6 = 9 := no_growth_nine_image (t 5) (u 5) (b 5) (b 6)
    (hu 5 (by decide)) (hf 5 (by decide)) tI.1
    (by simpa only [tI.2.1] using (show 0 ≤ 1 by decide))
    (by simpa only [tI.2.2] using (Nat.le_refl 1))
    (by rw [tI.2.1,tI.2.2]) hb5
  have hb7 : b 7 = 9+(t 6).delay.toNat := by
    simpa only [emit,tHg,Nat.one_ne_zero,if_false,tHl,hb6,
      Nat.add_zero,Nat.reduceMod,Nat.reduceAdd]
      using (hf 6 (by decide)).symm
  have hb7le : b 7 ≤ 9 := by
    have h := (hu 7 (by decide)).2.2.2.1
    rw [pr.gHigh] at h
    omega
  omega

/-- A second original column forces the first binary output to be eleven.
No binary assumption on the second output is needed for this endpoint. -/
theorem fifteen_first_output_eleven
    (s t u : Nat → State) (a b : Nat → Nat)
    (ht : ∀ r, r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (hu : ∀ r, r < 10 → Transition (t r) (b r) (u r))
    (hf : ∀ r, r < 10 → emit (t r) (b r) (u r).high = b (r+1))
    (hp : FifteenFamily s) (ha : a 10 = 0 ∨ a 10 = 11) :
    a 10 = 11 := by
  rcases ha with hz | ho
  · exact False.elim (zero_has_no_second_column s t u a b ht he hu hf hp hz)
  · exact ho

/-- With both outputs binary, the same two-column chain emits eleven then zero. -/
theorem fifteen_two_column_outputs
    (s t u : Nat → State) (a b : Nat → Nat)
    (ht : ∀ r, r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (hu : ∀ r, r < 10 → Transition (t r) (b r) (u r))
    (hf : ∀ r, r < 10 → emit (t r) (b r) (u r).high = b (r+1))
    (hp : FifteenFamily s)
    (ha : a 10 = 0 ∨ a 10 = 11) (hb : b 10 = 0 ∨ b 10 = 11) :
    a 10 = 11 ∧ b 10 = 0 := by
  have ha11 := fifteen_first_output_eleven s t u a b ht he hu hf hp ha
  have pr := first_profile s t a 1 (by decide) ht he hp (by simpa using ha11)
  have hF := hp.2.2.2.2.2.2.2.2.1
  have hE := hp.2.2.2.2.2.2.2.2.2
  have tFg : (t 8).overflow = 1 :=
    (next_overflow (s 8) (t 8) (a 8) (ht 8 (by decide))).trans hF.1
  have tFd : (t 8).delay.toNat ≤ 5 := by
    have hh := (ht 8 (by decide)).2.2.1
    have ha8 : a 8 = 14 := by simpa only [Nat.reduceMul,Nat.reduceAdd] using pr.fInput
    have h := next_delay (s 8) (t 8) (a 8) (ht 8 (by decide)) hF.1
    rw [ha8] at h
    have hq : (14+(t 8).high)/10 = 1 := by omega
    have hm := Nat.mod_add_div (14+(t 8).high) 10
    rw [hq] at hm
    omega
  have tEg : (t 9).overflow = 0 :=
    (next_overflow (s 9) (t 9) (a 9) (ht 9 (by decide))).trans hE.1
  have tEl : (t 9).low = 0 := by
    simpa only [pr.eInput,hE.2.1,Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv]
      using next_low (s 9) (t 9) (a 9) (ht 9 (by decide))
  have tEh : (t 9).high = 1 := pr.eHigh
  have hb9le : b 9 ≤ 14 := by
    have hm := Nat.mod_lt (b 8+(t 8).low) (by decide : 0 < 10)
    have h : b 9 = (b 8+(t 8).low)%10 + (t 8).delay.toNat := by
      simpa only [emit,tFg,Nat.one_ne_zero,if_false,Nat.reduceAdd]
        using (hf 8 (by decide)).symm
    omega
  refine ⟨ha11,?_⟩
  rcases hb with hz | ho
  · exact hz
  · have hq := (hu 9 (by decide)).1
    have hh := (hu 9 (by decide)).2.2.2.1
    have hhbit := (hu 9 (by decide)).2.2.1
    have hl := next_low (t 9) (u 9) (b 9) (hu 9 (by decide))
    have heq := no_growth_account (t 9) (u 9) (b 9) (b 10)
      (hu 9 (by decide)) (hf 9 (by decide)) tEg
    omega

private def entry (xs : List Nat) (i : Nat) : Nat := (xs[i]?).getD 0

private def witnessStart (v : Fin 3) (r : Nat) : State :=
  if r = 0 then
    ⟨1, if v.val = 0 then 0 else 1, if v.val = 2 then 1 else 0,
      if v.val = 1 then 4 else 5, true⟩
  else
    let g := entry [1,1,0,0,0,0,1,0,1,0] r
    ⟨g, entry [0,1,0,0,1,0,0,1,1,0] r,
      entry [0,0,1,1,0,0,0,1,1,0] r,
      if g = 0 then -1 else Int.ofNat (entry [5,9,0,0,0,0,9,0,0,0] r),
      true⟩

private def witnessInput (v : Fin 3) (r : Nat) : Nat :=
  if r = 0 then (if v.val = 2 then 9 else 0)
  else entry [0,5,15,10,1,3,7,16,14,5,11] r

private def witnessControl (v : Fin 3) (r : Nat) : Nat :=
  if r = 0 then (if v.val = 2 then 1 else 0)
  else entry [0,0,0,1,0,1,0,1,0,1] r

private def witnessMiddle (v : Fin 3) (r : Nat) : State :=
  nextState (witnessStart v r) (witnessInput v r) (witnessControl v r)

private def witnessSecondInput (v : Fin 3) (r : Nat) : Nat :=
  if r = 0 then (if v.val = 2 then 9 else 0)
  else entry [0,0,5,12,6,12,5,12,5,10,0] r

private def witnessSecondControl (v : Fin 3) (r : Nat) : Nat :=
  if r = 0 then (if v.val = 2 then 1 else 0)
  else entry [0,0,1,1,0,1,0,0,0,0] r

private def witnessFinish (v : Fin 3) (r : Nat) : State :=
  nextState (witnessMiddle v r) (witnessSecondInput v r) (witnessSecondControl v r)

private theorem fixed_data :
    ∀ v : Fin 3,
    FifteenFamily (witnessStart v) ∧
    (witnessStart v 0).low = (if v.val = 0 then 0 else 1) ∧
    (witnessStart v 0).high = (if v.val = 2 then 1 else 0) ∧
    (witnessStart v 0).delay.toNat = (if v.val = 1 then 4 else 5) ∧
    (∀ r : Fin 10,
      Transition (witnessStart v r.val) (witnessInput v r.val) (witnessMiddle v r.val) ∧
      emit (witnessStart v r.val) (witnessInput v r.val) (witnessMiddle v r.val).high =
        witnessInput v (r.val+1)) ∧
    (∀ r : Fin 10,
      Transition (witnessMiddle v r.val) (witnessSecondInput v r.val) (witnessFinish v r.val) ∧
      emit (witnessMiddle v r.val) (witnessSecondInput v r.val) (witnessFinish v r.val).high =
        witnessSecondInput v (r.val+1)) ∧
    witnessInput v 10 = 11 ∧ witnessSecondInput v 10 = 0 := by
  decide +kernel

/-- Each of the three saved R port choices has a coherent local two-column
continuation. This endpoint deliberately makes no complete-word claim. -/
theorem fifteen_fixed_two_column_continuations (v : Fin 3) :
    ∃ (s t u : Nat → State) (a b : Nat → Nat),
    FifteenFamily s ∧
    (s 0).low = (if v.val = 0 then 0 else 1) ∧
    (s 0).high = (if v.val = 2 then 1 else 0) ∧
    (s 0).delay.toNat = (if v.val = 1 then 4 else 5) ∧
    (∀ r, r < 10 → Transition (s r) (a r) (t r)) ∧
    (∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1)) ∧
    (∀ r, r < 10 → Transition (t r) (b r) (u r)) ∧
    (∀ r, r < 10 → emit (t r) (b r) (u r).high = b (r+1)) ∧
    a 10 = 11 ∧ b 10 = 0 := by
  obtain ⟨hp,hl,hh,hd,ht,hu,ha,hb⟩ := fixed_data v
  refine ⟨witnessStart v,witnessMiddle v,witnessFinish v,
    witnessInput v,witnessSecondInput v,hp,hl,hh,hd,?_,?_,?_,?_,ha,hb⟩
  · intro r hr
    exact (ht ⟨r,hr⟩).1
  · intro r hr
    exact (ht ⟨r,hr⟩).2
  · intro r hr
    exact (hu ⟨r,hr⟩).1
  · intro r hr
    exact (hu ⟨r,hr⟩).2

#print axioms fifteen_first_output_eleven
#print axioms fifteen_two_column_outputs
#print axioms fifteen_fixed_two_column_continuations
end Direct196Overflow.AZeroBinaryTailTwoColumn
