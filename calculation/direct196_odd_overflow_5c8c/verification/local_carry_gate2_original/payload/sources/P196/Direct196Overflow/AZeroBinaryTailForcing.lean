import P196.Agent107FoldedTransducer.Agent107TransducerOutput

/-!
Symbolic reverse forcing from a binary final coefficient.
All transitions and emitted coefficients belong to the same original
column. No new outgoing-row evaluation or centre inference is used.
The long consequence addresses the surviving m5 boundary pattern.
-/
namespace Direct196Overflow.AZeroBinaryTailForcing
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false

private theorem binary_zero_port
    (s t : State) (q c : Nat) (ht : Transition s q t)
    (he : emit s q t.high = c)
    (hg : s.overflow = 0) (hl : s.low = 0) (hh : s.high = 0)
    (hc : c = 0 ∨ c = 11) :
    (q = 0 ∧ t.high = 0 ∧ c = 0) ∨
      (q = 5 ∧ t.high = 1 ∧ c = 11) := by
  have hb : t.high ≤ 1 := ht.2.2.1
  have hquot : (q + t.high) / 10 = 0 := ht.2.2.2.1.trans hh
  have hq : q < 10 := by omega
  have hsum : q + t.high < 10 := by omega
  have hem : c = q % 10 + (q + t.high) % 10 := by
    simpa only [emit,hg,if_true,hl,Nat.add_zero] using he.symm
  rw [Nat.mod_eq_of_lt hq,Nat.mod_eq_of_lt hsum] at hem
  omega

private theorem zero_one_small_image
    (s t : State) (q c : Nat) (ht : Transition s q t)
    (he : emit s q t.high = c)
    (hg : s.overflow = 0) (hl : s.low = 0) (hh : s.high = 1)
    (hc : c < 9) :
    c + 20 = 2*q + t.high := by
  have hbound : q ≤ 18 := ht.1
  have hb : t.high ≤ 1 := ht.2.2.1
  have hquot : (q + t.high) / 10 = 1 := ht.2.2.2.1.trans hh
  have hq9 : 9 ≤ q := by omega
  have hem : c = q % 10 + (q + t.high) % 10 := by
    simpa only [emit,hg,if_true,hl,Nat.add_zero] using he.symm
  have hne : q ≠ 9 := by
    intro h9
    have hb1 : t.high = 1 := by omega
    have hc9 : c = 9 := by
      simpa only [h9,hb1,Nat.reduceAdd,Nat.reduceMod] using hem
    omega
  have hfloor : q / 10 = 1 := by omega
  have hm0 := Nat.mod_add_div q 10
  have hm1 := Nat.mod_add_div (q + t.high) 10
  rw [hfloor] at hm0
  rw [hquot] at hm1
  omega

private theorem one_zero_nonexceptional_image
    (s t : State) (q c : Nat) (ht : Transition s q t)
    (he : emit s q t.high = c)
    (hg : s.overflow = 0) (hl : s.low = 1) (hh : s.high = 0)
    (hc0 : c ≠ 0) (hc9 : c ≠ 9) :
    c = 2*q + 1 + t.high := by
  have hb : t.high ≤ 1 := ht.2.2.1
  have hquot : (q + t.high) / 10 = 0 := ht.2.2.2.1.trans hh
  have hq9 : q ≤ 9 := by omega
  have hem : c = (q + 1) % 10 + (q + t.high) % 10 := by
    simpa only [emit,hg,if_true,hl] using he.symm
  have hne : q ≠ 9 := by
    intro h9
    have hcases : t.high = 0 ∨ t.high = 1 := by omega
    rcases hcases with h0 | h1
    · have hc : c = 9 := by
        simpa only [h9,h0,Nat.reduceAdd,Nat.reduceMod] using hem
      exact hc9 hc
    · have hc : c = 0 := by
        simpa only [h9,h1,Nat.reduceAdd,Nat.reduceMod] using hem
      exact hc0 hc
  have hsum0 : q + 1 < 10 := by omega
  have hsum1 : q + t.high < 10 := by omega
  rw [Nat.mod_eq_of_lt hsum0,Nat.mod_eq_of_lt hsum1] at hem
  omega

private theorem terminal_three_inputs
    (g f e g' f' e' : State) (a b c d : Nat)
    (hgt : Transition g a g') (hft : Transition f b f')
    (het : Transition e c e')
    (hge : emit g a g'.high = b)
    (hfe : emit f b f'.high = c)
    (hee : emit e c e'.high = d)
    (hg : g.overflow = 0 ∧ g.low = 1 ∧ g.high = 1)
    (hf : f.overflow = 1 ∧ f.low = 1 ∧ f.high = 1 ∧ f.delay.toNat = 0)
    (he : e.overflow = 0 ∧ e.low = 0 ∧ e.high = 0)
    (hd : d = 0 ∨ d = 11) :
    a = 14 ∨ a = 16 := by
  have hbinary := binary_zero_port e e' c d het hee he.1 he.2.1 he.2.2 hd
  have hc : c = 0 ∨ c = 5 := by omega
  have hfb : b ≤ 18 := hft.1
  have hfh : f'.high ≤ 1 := hft.2.2.1
  have hfq : (b + f'.high) / 10 = 1 := hft.2.2.2.1.trans hf.2.2.1
  have hfquot : (b + 1) / 10 = 1 := by omega
  have hfemit : c = (b + 1) % 10 := by
    simpa only [emit,hf.1,Nat.one_ne_zero,if_false,hf.2.1,hf.2.2.2,
      Nat.add_zero] using hfe.symm
  have hfm := Nat.mod_add_div (b+1) 10
  rw [hfquot] at hfm
  have hb : b = 9 ∨ b = 14 := by omega
  have hga : a ≤ 18 := hgt.1
  have hgh : g'.high ≤ 1 := hgt.2.2.1
  have hgq : (a + g'.high) / 10 = 1 := hgt.2.2.2.1.trans hg.2.2
  have hg9 : 9 ≤ a := by omega
  have hgemit : b = (a + 1) % 10 + (a + g'.high) % 10 := by
    simpa only [emit,hg.1,if_true,hg.2.1] using hge.symm
  have hgne : a ≠ 9 := by
    intro h9
    have hh1 : g'.high = 1 := by omega
    have hb0 : b = 0 := by
      simpa only [h9,hh1,Nat.reduceAdd,Nat.reduceMod] using hgemit
    omega
  have hgquot : (a+1) / 10 = 1 := by omega
  have hgm0 := Nat.mod_add_div (a+1) 10
  have hgm1 := Nat.mod_add_div (a+g'.high) 10
  rw [hgquot] at hgm0
  rw [hgq] at hgm1
  omega

/-- Eight coupled rows with the retained L/K/J/I/H/G/F/E ports
force the exact L coefficient12. The final coefficient is binary. -/
theorem binary_tail_forces_twelve
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 8 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 8 → emit (s r) (a r) (t r).high = a (r+1))
    (hL : (s 0).overflow = 0 ∧ (s 0).low = 0 ∧ (s 0).high = 1)
    (hK : (s 1).overflow = 0 ∧ (s 1).low = 1 ∧ (s 1).high = 0)
    (hJ : (s 2).overflow = 0 ∧ (s 2).low = 0 ∧ (s 2).high = 1)
    (hI : (s 3).overflow = 0 ∧ (s 3).low = 1 ∧ (s 3).high = 0)
    (hH : (s 4).overflow = 1 ∧ (s 4).low = 0 ∧
      (s 4).high = 0 ∧ (s 4).delay.toNat = 9)
    (hG : (s 5).overflow = 0 ∧ (s 5).low = 1 ∧ (s 5).high = 1)
    (hF : (s 6).overflow = 1 ∧ (s 6).low = 1 ∧
      (s 6).high = 1 ∧ (s 6).delay.toNat = 0)
    (hE : (s 7).overflow = 0 ∧ (s 7).low = 0 ∧ (s 7).high = 0)
    (hbinary : a 8 = 0 ∨ a 8 = 11) :
    a 0 = 12 := by
  have he0 : emit (s 0) (a 0) (t 0).high = a 1 := by
    simpa only [Nat.reduceAdd] using he 0 (by decide)
  have he1 : emit (s 1) (a 1) (t 1).high = a 2 := by
    simpa only [Nat.reduceAdd] using he 1 (by decide)
  have he2 : emit (s 2) (a 2) (t 2).high = a 3 := by
    simpa only [Nat.reduceAdd] using he 2 (by decide)
  have he3 : emit (s 3) (a 3) (t 3).high = a 4 := by
    simpa only [Nat.reduceAdd] using he 3 (by decide)
  have he4 : emit (s 4) (a 4) (t 4).high = a 5 := by
    simpa only [Nat.reduceAdd] using he 4 (by decide)
  have he5 : emit (s 5) (a 5) (t 5).high = a 6 := by
    simpa only [Nat.reduceAdd] using he 5 (by decide)
  have he6 : emit (s 6) (a 6) (t 6).high = a 7 := by
    simpa only [Nat.reduceAdd] using he 6 (by decide)
  have he7 : emit (s 7) (a 7) (t 7).high = a 8 := by
    simpa only [Nat.reduceAdd] using he 7 (by decide)
  have ha5 := terminal_three_inputs (s 5) (s 6) (s 7)
    (t 5) (t 6) (t 7) (a 5) (a 6) (a 7) (a 8)
    (ht 5 (by decide)) (ht 6 (by decide)) (ht 7 (by decide))
    he5 he6 he7 hG hF hE hbinary
  have ht4 := ht 4 (by decide)
  have hq4 : (a 4 + (t 4).high) / 10 = 0 := ht4.2.2.2.1.trans hH.2.2.1
  have ha4lt : a 4 < 10 := by omega
  have ha4emit : a 5 = a 4 + 9 := by
    simpa only [emit,hH.1,Nat.one_ne_zero,if_false,hH.2.1,
      Nat.add_zero,Nat.mod_eq_of_lt ha4lt,hH.2.2.2] using he4.symm
  have ha4 : a 4 = 5 ∨ a 4 = 7 := by omega
  have hi := one_zero_nonexceptional_image (s 3) (t 3) (a 3) (a 4)
    (ht 3 (by decide)) he3 hI.1 hI.2.1 hI.2.2 (by omega) (by omega)
  have hb3 : (t 3).high ≤ 1 := (ht 3 (by decide)).2.2.1
  have ha3 : a 3 = 2 ∨ a 3 = 3 := by omega
  have hj := zero_one_small_image (s 2) (t 2) (a 2) (a 3)
    (ht 2 (by decide)) he2 hJ.1 hJ.2.1 hJ.2.2 (by omega)
  have hb2 : (t 2).high ≤ 1 := (ht 2 (by decide)).2.2.1
  have ha2 : a 2 = 11 := by omega
  have hk := one_zero_nonexceptional_image (s 1) (t 1) (a 1) (a 2)
    (ht 1 (by decide)) he1 hK.1 hK.2.1 hK.2.2 (by omega) (by omega)
  have hb1 : (t 1).high ≤ 1 := (ht 1 (by decide)).2.2.1
  have ha1 : a 1 = 5 := by omega
  have hl := zero_one_small_image (s 0) (t 0) (a 0) (a 1)
    (ht 0 (by decide)) he0 hL.1 hL.2.1 hL.2.2 (by omega)
  have hb0 : (t 0).high ≤ 1 := (ht 0 (by decide)).2.2.1
  omega

/-- Adding the same preceding growing P row forces its delay at least3.
Hence delay0,1,2 cannot have a further original coupled column. -/
theorem small_source_delay_impossible
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 9 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 9 → emit (s r) (a r) (t r).high = a (r+1))
    (hP : (s 0).overflow = 1 ∧ (s 0).delay.toNat ≤ 2)
    (hL : (s 1).overflow = 0 ∧ (s 1).low = 0 ∧ (s 1).high = 1)
    (hK : (s 2).overflow = 0 ∧ (s 2).low = 1 ∧ (s 2).high = 0)
    (hJ : (s 3).overflow = 0 ∧ (s 3).low = 0 ∧ (s 3).high = 1)
    (hI : (s 4).overflow = 0 ∧ (s 4).low = 1 ∧ (s 4).high = 0)
    (hH : (s 5).overflow = 1 ∧ (s 5).low = 0 ∧
      (s 5).high = 0 ∧ (s 5).delay.toNat = 9)
    (hG : (s 6).overflow = 0 ∧ (s 6).low = 1 ∧ (s 6).high = 1)
    (hF : (s 7).overflow = 1 ∧ (s 7).low = 1 ∧
      (s 7).high = 1 ∧ (s 7).delay.toNat = 0)
    (hE : (s 8).overflow = 0 ∧ (s 8).low = 0 ∧ (s 8).high = 0)
    (hbinary : a 9 = 0 ∨ a 9 = 11) :
    False := by
  have htail := binary_tail_forces_twelve
    (fun r => s (r+1)) (fun r => t (r+1)) (fun r => a (r+1))
    (by intro r hr; exact ht (r+1) (by omega))
    (by
      intro r hr
      simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
        using he (r+1) (by omega))
    hL hK hJ hI hH hG hF hE hbinary
  have ha1 : a 1 = 12 := htail
  have he0 : a 1 = (a 0 + (s 0).low) % 10 + (s 0).delay.toNat := by
    simpa only [emit,hP.1,Nat.one_ne_zero,if_false,Nat.reduceAdd]
      using (he 0 (by decide)).symm
  have hrem := Nat.mod_lt (a 0 + (s 0).low) (by decide : 0 < 10)
  omega

#print axioms binary_tail_forces_twelve
#print axioms small_source_delay_impossible

/-- A zero/zero nongrowth port has its unreduced affine output. -/
private theorem zero_zero_image
    (s t : State) (q c : Nat) (ht : Transition s q t)
    (he : emit s q t.high = c)
    (hg : s.overflow = 0) (hl : s.low = 0) (hh : s.high = 0) :
    c = 2*q + t.high := by
  have hquot : (q + t.high) / 10 = 0 := ht.2.2.2.1.trans hh
  have hq : q < 10 := by omega
  have hsum : q + t.high < 10 := by omega
  have hem : c = q % 10 + (q + t.high) % 10 := by
    simpa only [emit,hg,if_true,hl,Nat.add_zero] using he.symm
  rw [Nat.mod_eq_of_lt hq,Nat.mod_eq_of_lt hsum] at hem
  omega

/-- The alternate retained L/K/J/I/H/G/F/E ports force L coefficient
six plus the actual H high carry. The H delay is eight plus that carry. -/
theorem binary_tail_forces_six_add_eta
    (s t : Nat → State) (a : Nat → Nat) (eta : Nat) (heta : eta ≤ 1)
    (ht : ∀ r, r < 8 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 8 → emit (s r) (a r) (t r).high = a (r+1))
    (hL : (s 0).overflow = 0 ∧ (s 0).low = 0 ∧ (s 0).high = 0)
    (hK : (s 1).overflow = 0 ∧ (s 1).low = 0 ∧ (s 1).high = 1)
    (hJ : (s 2).overflow = 0 ∧ (s 2).low = 0 ∧ (s 2).high = 0)
    (hI : (s 3).overflow = 0 ∧ (s 3).low = 1 ∧ (s 3).high = 1)
    (hH : (s 4).overflow = 1 ∧ (s 4).low = 1 ∧
      (s 4).high = eta ∧ (s 4).delay.toNat = 8+eta)
    (hG : (s 5).overflow = 0 ∧ (s 5).low = 1 ∧ (s 5).high = 1)
    (hF : (s 6).overflow = 1 ∧ (s 6).low = 1 ∧
      (s 6).high = 1 ∧ (s 6).delay.toNat = 0)
    (hE : (s 7).overflow = 0 ∧ (s 7).low = 0 ∧ (s 7).high = 0)
    (hbinary : a 8 = 0 ∨ a 8 = 11) :
    a 0 = 6+eta := by
  have he0 : emit (s 0) (a 0) (t 0).high = a 1 := by
    simpa only [Nat.reduceAdd] using he 0 (by decide)
  have he1 : emit (s 1) (a 1) (t 1).high = a 2 := by
    simpa only [Nat.reduceAdd] using he 1 (by decide)
  have he2 : emit (s 2) (a 2) (t 2).high = a 3 := by
    simpa only [Nat.reduceAdd] using he 2 (by decide)
  have he3 : emit (s 3) (a 3) (t 3).high = a 4 := by
    simpa only [Nat.reduceAdd] using he 3 (by decide)
  have he4 : emit (s 4) (a 4) (t 4).high = a 5 := by
    simpa only [Nat.reduceAdd] using he 4 (by decide)
  have he5 : emit (s 5) (a 5) (t 5).high = a 6 := by
    simpa only [Nat.reduceAdd] using he 5 (by decide)
  have he6 : emit (s 6) (a 6) (t 6).high = a 7 := by
    simpa only [Nat.reduceAdd] using he 6 (by decide)
  have he7 : emit (s 7) (a 7) (t 7).high = a 8 := by
    simpa only [Nat.reduceAdd] using he 7 (by decide)
  have ha5 := terminal_three_inputs (s 5) (s 6) (s 7)
    (t 5) (t 6) (t 7) (a 5) (a 6) (a 7) (a 8)
    (ht 5 (by decide)) (ht 6 (by decide)) (ht 7 (by decide))
    he5 he6 he7 hG hF hE hbinary
  have ht4 := ht 4 (by decide)
  have hb4 : (t 4).high ≤ 1 := ht4.2.2.1
  have hbound4 : a 4 ≤ 18 := ht4.1
  have hq4 : (a 4 + (t 4).high) / 10 = eta :=
    ht4.2.2.2.1.trans hH.2.2.1
  have hhem : a 5 = (a 4 + 1) % 10 + (8+eta) := by
    simpa only [emit,hH.1,Nat.one_ne_zero,if_false,hH.2.1,hH.2.2.2]
      using he4.symm
  have hm4 := Nat.mod_add_div (a 4 + 1) 10
  have hfloor4 : (a 4 + 1) / 10 ≤ 1 := by omega
  have ha4 :
      (eta = 0 ∧ (a 4 = 5 ∨ a 4 = 7)) ∨
      (eta = 1 ∧ (a 4 = 14 ∨ a 4 = 16)) := by
    have hcases : eta = 0 ∨ eta = 1 := by omega
    rcases hcases with h0 | h1
    · left
      constructor
      · exact h0
      · omega
    · right
      constructor
      · exact h1
      · omega
  have ht3 := ht 3 (by decide)
  have hb3 : (t 3).high ≤ 1 := ht3.2.2.1
  have hbound3 : a 3 ≤ 18 := ht3.1
  have hq3 : (a 3 + (t 3).high) / 10 = 1 :=
    ht3.2.2.2.1.trans hI.2.2
  have hge3 : 9 ≤ a 3 := by omega
  have hiem : a 4 = (a 3 + 1) % 10 + (a 3 + (t 3).high) % 10 := by
    simpa only [emit,hI.1,if_true,hI.2.1] using he3.symm
  have hne3 : a 3 ≠ 9 := by
    intro h9
    have hb31 : (t 3).high = 1 := by omega
    have ha40 : a 4 = 0 := by
      simpa only [h9,hb31,Nat.reduceAdd,Nat.reduceMod] using hiem
    omega
  have hfloor3 : (a 3 + 1) / 10 = 1 := by omega
  have hm30 := Nat.mod_add_div (a 3 + 1) 10
  have hm31 := Nat.mod_add_div (a 3 + (t 3).high) 10
  rw [hfloor3] at hm30
  rw [hq3] at hm31
  have ha3 :
      (eta = 0 ∧ (a 3 = 12 ∨ a 3 = 13)) ∨
      (eta = 1 ∧ (a 3 = 16 ∨ a 3 = 17)) := by omega
  have hj := zero_zero_image (s 2) (t 2) (a 2) (a 3)
    (ht 2 (by decide)) he2 hJ.1 hJ.2.1 hJ.2.2
  have hb2 : (t 2).high ≤ 1 := (ht 2 (by decide)).2.2.1
  have ha2 : a 2 = 6 + 2*eta := by omega
  have hk := zero_one_small_image (s 1) (t 1) (a 1) (a 2)
    (ht 1 (by decide)) he1 hK.1 hK.2.1 hK.2.2 (by omega)
  have hb1 : (t 1).high ≤ 1 := (ht 1 (by decide)).2.2.1
  have ha1 : a 1 = 13+eta := by omega
  have hl := zero_zero_image (s 0) (t 0) (a 0) (a 1)
    (ht 0 (by decide)) he0 hL.1 hL.2.1 hL.2.2
  have hb0 : (t 0).high ≤ 1 := (ht 0 (by decide)).2.2.1
  omega

/-- Two preceding growing rows R/P, with actual P low/high ports one,
must supply combined delay at least six plus the H high carry. -/
theorem binary_tail_delay_sum_lower_bound
    (s t : Nat → State) (a : Nat → Nat) (eta : Nat) (heta : eta ≤ 1)
    (ht : ∀ r, r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (hR : (s 0).overflow = 1)
    (hP : (s 1).overflow = 1 ∧ (s 1).low = 1 ∧ (s 1).high = 1)
    (hL : (s 2).overflow = 0 ∧ (s 2).low = 0 ∧ (s 2).high = 0)
    (hK : (s 3).overflow = 0 ∧ (s 3).low = 0 ∧ (s 3).high = 1)
    (hJ : (s 4).overflow = 0 ∧ (s 4).low = 0 ∧ (s 4).high = 0)
    (hI : (s 5).overflow = 0 ∧ (s 5).low = 1 ∧ (s 5).high = 1)
    (hH : (s 6).overflow = 1 ∧ (s 6).low = 1 ∧
      (s 6).high = eta ∧ (s 6).delay.toNat = 8+eta)
    (hG : (s 7).overflow = 0 ∧ (s 7).low = 1 ∧ (s 7).high = 1)
    (hF : (s 8).overflow = 1 ∧ (s 8).low = 1 ∧
      (s 8).high = 1 ∧ (s 8).delay.toNat = 0)
    (hE : (s 9).overflow = 0 ∧ (s 9).low = 0 ∧ (s 9).high = 0)
    (hbinary : a 10 = 0 ∨ a 10 = 11) :
    6+eta ≤ (s 0).delay.toNat + (s 1).delay.toNat := by
  have htail := binary_tail_forces_six_add_eta
    (fun r => s (r+2)) (fun r => t (r+2)) (fun r => a (r+2))
    eta heta
    (by intro r hr; exact ht (r+2) (by omega))
    (by
      intro r hr
      simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
        using he (r+2) (by omega))
    hL hK hJ hI hH hG hF hE hbinary
  have ha2 : a 2 = 6+eta := htail
  have ht1 := ht 1 (by decide)
  have hb1 : (t 1).high ≤ 1 := ht1.2.2.1
  have hbound1 : a 1 ≤ 18 := ht1.1
  have hq1 : (a 1 + (t 1).high) / 10 = 1 :=
    ht1.2.2.2.1.trans hP.2.2
  have hfloor1 : (a 1 + 1) / 10 = 1 := by omega
  have he0 : a 1 = (a 0 + (s 0).low) % 10 + (s 0).delay.toNat := by
    simpa only [emit,hR,Nat.one_ne_zero,if_false,Nat.reduceAdd]
      using (he 0 (by decide)).symm
  have he1 : a 2 = (a 1 + 1) % 10 + (s 1).delay.toNat := by
    simpa only [emit,hP.1,Nat.one_ne_zero,if_false,hP.2.1,Nat.reduceAdd]
      using (he 1 (by decide)).symm
  have hm1 := Nat.mod_add_div (a 1 + 1) 10
  rw [hfloor1] at hm1
  have hrem := Nat.mod_lt (a 0 + (s 0).low) (by decide : 0 < 10)
  omega

#print axioms binary_tail_forces_six_add_eta
#print axioms binary_tail_delay_sum_lower_bound

private theorem swapped_binary_tail_forces_six_add_eta
    (s t : Nat → State) (a : Nat → Nat) (eta : Nat) (heta : eta ≤ 1)
    (ht : ∀ r, r < 8 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 8 → emit (s r) (a r) (t r).high = a (r+1))
    (hL : (s 0).overflow = 0 ∧ (s 0).low = 0 ∧ (s 0).high = 0)
    (hK : (s 1).overflow = 0 ∧ (s 1).low = 0 ∧ (s 1).high = 1)
    (hJ : (s 2).overflow = 0 ∧ (s 2).low = 1 ∧ (s 2).high = 0)
    (hI : (s 3).overflow = 0 ∧ (s 3).low = 0 ∧ (s 3).high = 1)
    (hH : (s 4).overflow = 1 ∧ (s 4).low = 1 ∧
      (s 4).high = eta ∧ (s 4).delay.toNat = 8+eta)
    (hG : (s 5).overflow = 0 ∧ (s 5).low = 1 ∧ (s 5).high = 1)
    (hF : (s 6).overflow = 1 ∧ (s 6).low = 1 ∧
      (s 6).high = 1 ∧ (s 6).delay.toNat = 0)
    (hE : (s 7).overflow = 0 ∧ (s 7).low = 0 ∧ (s 7).high = 0)
    (hbinary : a 8 = 0 ∨ a 8 = 11) :
    a 0 = 6+eta := by
  have he0 : emit (s 0) (a 0) (t 0).high = a 1 := by
    simpa only [Nat.reduceAdd] using he 0 (by decide)
  have he1 : emit (s 1) (a 1) (t 1).high = a 2 := by
    simpa only [Nat.reduceAdd] using he 1 (by decide)
  have he2 : emit (s 2) (a 2) (t 2).high = a 3 := by
    simpa only [Nat.reduceAdd] using he 2 (by decide)
  have he3 : emit (s 3) (a 3) (t 3).high = a 4 := by
    simpa only [Nat.reduceAdd] using he 3 (by decide)
  have he4 : emit (s 4) (a 4) (t 4).high = a 5 := by
    simpa only [Nat.reduceAdd] using he 4 (by decide)
  have he5 : emit (s 5) (a 5) (t 5).high = a 6 := by
    simpa only [Nat.reduceAdd] using he 5 (by decide)
  have he6 : emit (s 6) (a 6) (t 6).high = a 7 := by
    simpa only [Nat.reduceAdd] using he 6 (by decide)
  have he7 : emit (s 7) (a 7) (t 7).high = a 8 := by
    simpa only [Nat.reduceAdd] using he 7 (by decide)
  have ha5 := terminal_three_inputs (s 5) (s 6) (s 7)
    (t 5) (t 6) (t 7) (a 5) (a 6) (a 7) (a 8)
    (ht 5 (by decide)) (ht 6 (by decide)) (ht 7 (by decide))
    he5 he6 he7 hG hF hE hbinary
  have ht4 := ht 4 (by decide)
  have hb4 : (t 4).high ≤ 1 := ht4.2.2.1
  have hbound4 : a 4 ≤ 18 := ht4.1
  have hq4 : (a 4 + (t 4).high) / 10 = eta :=
    ht4.2.2.2.1.trans hH.2.2.1
  have hhem : a 5 = (a 4 + 1) % 10 + (8+eta) := by
    simpa only [emit,hH.1,Nat.one_ne_zero,if_false,hH.2.1,hH.2.2.2]
      using he4.symm
  have hm4 := Nat.mod_add_div (a 4 + 1) 10
  have hfloor4 : (a 4 + 1) / 10 ≤ 1 := by omega
  have ha4 :
      (eta = 0 ∧ (a 4 = 5 ∨ a 4 = 7)) ∨
      (eta = 1 ∧ (a 4 = 14 ∨ a 4 = 16)) := by
    have hcases : eta = 0 ∨ eta = 1 := by omega
    rcases hcases with h0 | h1
    · left
      constructor
      · exact h0
      · omega
    · right
      constructor
      · exact h1
      · omega
  have ht3 := ht 3 (by decide)
  have hb3 : (t 3).high ≤ 1 := ht3.2.2.1
  have hbound3 : a 3 ≤ 18 := ht3.1
  have hq3 : (a 3 + (t 3).high) / 10 = 1 :=
    ht3.2.2.2.1.trans hI.2.2
  have hge3 : 9 ≤ a 3 := by omega
  have hiem : a 4 = a 3 % 10 + (a 3 + (t 3).high) % 10 := by
    simpa only [emit,hI.1,if_true,hI.2.1,Nat.add_zero] using he3.symm
  have hne3 : a 3 ≠ 9 := by
    intro h9
    have hb31 : (t 3).high = 1 := by omega
    have ha49 : a 4 = 9 := by
      simpa only [h9,hb31,Nat.reduceAdd,Nat.reduceMod] using hiem
    omega
  have hfloor3 : a 3 / 10 = 1 := by omega
  have hm30 := Nat.mod_add_div (a 3) 10
  have hm31 := Nat.mod_add_div (a 3 + (t 3).high) 10
  rw [hfloor3] at hm30
  rw [hq3] at hm31
  have ha3 :
      (eta = 0 ∧ (a 3 = 12 ∨ a 3 = 13)) ∨
      (eta = 1 ∧ (a 3 = 17 ∨ a 3 = 18)) := by omega
  have hj := one_zero_nonexceptional_image (s 2) (t 2) (a 2) (a 3)
    (ht 2 (by decide)) he2 hJ.1 hJ.2.1 hJ.2.2 (by omega) (by omega)
  have hb2 : (t 2).high ≤ 1 := (ht 2 (by decide)).2.2.1
  have ha2 :
      (eta = 0 ∧ (a 2 = 5 ∨ a 2 = 6)) ∨
      (eta = 1 ∧ a 2 = 8) := by omega
  have hk := zero_one_small_image (s 1) (t 1) (a 1) (a 2)
    (ht 1 (by decide)) he1 hK.1 hK.2.1 hK.2.2 (by omega)
  have hb1 : (t 1).high ≤ 1 := (ht 1 (by decide)).2.2.1
  have ha1 :
      (eta = 0 ∧ (a 1 = 12 ∨ a 1 = 13)) ∨
      (eta = 1 ∧ a 1 = 14) := by omega
  have hl := zero_zero_image (s 0) (t 0) (a 0) (a 1)
    (ht 0 (by decide)) he0 hL.1 hL.2.1 hL.2.2
  have hb0 : (t 0).high ≤ 1 := (ht 0 (by decide)).2.2.1
  omega

private theorem two_growth_output_le_delay_sum
    (r r' p p' : State) (a b c : Nat)
    (ht : Transition p b p')
    (her : emit r a r'.high = b) (hep : emit p b p'.high = c)
    (hr : r.overflow = 1)
    (hp : p.overflow = 1 ∧ p.low = 1 ∧ p.high = 1) :
    c ≤ r.delay.toNat + p.delay.toNat := by
  have hb : p'.high ≤ 1 := ht.2.2.1
  have hbound : b ≤ 18 := ht.1
  have hq : (b + p'.high) / 10 = 1 := ht.2.2.2.1.trans hp.2.2
  have hfloor : (b + 1) / 10 = 1 := by omega
  have he0 : b = (a + r.low) % 10 + r.delay.toNat := by
    simpa only [emit,hr,Nat.one_ne_zero,if_false] using her.symm
  have he1 : c = (b + 1) % 10 + p.delay.toNat := by
    simpa only [emit,hp.1,Nat.one_ne_zero,if_false,hp.2.1] using hep.symm
  have hm := Nat.mod_add_div (b + 1) 10
  rw [hfloor] at hm
  have hrem := Nat.mod_lt (a + r.low) (by decide : 0 < 10)
  omega

/-- Either complementary J/I low-port pattern has the same exact
backward coefficient forcing. Every original transition remains explicit. -/
theorem binary_tail_complementary_ports_force_six_add_eta
    (s t : Nat → State) (a : Nat → Nat) (eta : Nat) (heta : eta ≤ 1)
    (ht : ∀ r, r < 8 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 8 → emit (s r) (a r) (t r).high = a (r+1))
    (hL : (s 0).overflow = 0 ∧ (s 0).low = 0 ∧ (s 0).high = 0)
    (hK : (s 1).overflow = 0 ∧ (s 1).low = 0 ∧ (s 1).high = 1)
    (hJI :
      ((s 2).overflow = 0 ∧ (s 2).low = 0 ∧ (s 2).high = 0) ∧
        ((s 3).overflow = 0 ∧ (s 3).low = 1 ∧ (s 3).high = 1) ∨
      ((s 2).overflow = 0 ∧ (s 2).low = 1 ∧ (s 2).high = 0) ∧
        ((s 3).overflow = 0 ∧ (s 3).low = 0 ∧ (s 3).high = 1))
    (hH : (s 4).overflow = 1 ∧ (s 4).low = 1 ∧
      (s 4).high = eta ∧ (s 4).delay.toNat = 8+eta)
    (hG : (s 5).overflow = 0 ∧ (s 5).low = 1 ∧ (s 5).high = 1)
    (hF : (s 6).overflow = 1 ∧ (s 6).low = 1 ∧
      (s 6).high = 1 ∧ (s 6).delay.toNat = 0)
    (hE : (s 7).overflow = 0 ∧ (s 7).low = 0 ∧ (s 7).high = 0)
    (hbinary : a 8 = 0 ∨ a 8 = 11) :
    a 0 = 6+eta := by
  rcases hJI with ⟨hJ,hI⟩ | ⟨hJ,hI⟩
  · exact binary_tail_forces_six_add_eta
      s t a eta heta ht he hL hK hJ hI hH hG hF hE hbinary
  · exact swapped_binary_tail_forces_six_add_eta
      s t a eta heta ht he hL hK hJ hI hH hG hF hE hbinary

/-- The combined delay bound holds for either complementary J/I
low-port pattern, with the same preceding growing R/P transitions. -/
theorem binary_tail_complementary_delay_sum_lower_bound
    (s t : Nat → State) (a : Nat → Nat) (eta : Nat) (heta : eta ≤ 1)
    (ht : ∀ r, r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (hR : (s 0).overflow = 1)
    (hP : (s 1).overflow = 1 ∧ (s 1).low = 1 ∧ (s 1).high = 1)
    (hL : (s 2).overflow = 0 ∧ (s 2).low = 0 ∧ (s 2).high = 0)
    (hK : (s 3).overflow = 0 ∧ (s 3).low = 0 ∧ (s 3).high = 1)
    (hJI :
      ((s 4).overflow = 0 ∧ (s 4).low = 0 ∧ (s 4).high = 0) ∧
        ((s 5).overflow = 0 ∧ (s 5).low = 1 ∧ (s 5).high = 1) ∨
      ((s 4).overflow = 0 ∧ (s 4).low = 1 ∧ (s 4).high = 0) ∧
        ((s 5).overflow = 0 ∧ (s 5).low = 0 ∧ (s 5).high = 1))
    (hH : (s 6).overflow = 1 ∧ (s 6).low = 1 ∧
      (s 6).high = eta ∧ (s 6).delay.toNat = 8+eta)
    (hG : (s 7).overflow = 0 ∧ (s 7).low = 1 ∧ (s 7).high = 1)
    (hF : (s 8).overflow = 1 ∧ (s 8).low = 1 ∧
      (s 8).high = 1 ∧ (s 8).delay.toNat = 0)
    (hE : (s 9).overflow = 0 ∧ (s 9).low = 0 ∧ (s 9).high = 0)
    (hbinary : a 10 = 0 ∨ a 10 = 11) :
    6+eta ≤ (s 0).delay.toNat + (s 1).delay.toNat := by
  have htail := binary_tail_complementary_ports_force_six_add_eta
    (fun r => s (r+2)) (fun r => t (r+2)) (fun r => a (r+2))
    eta heta
    (by intro r hr; exact ht (r+2) (by omega))
    (by
      intro r hr
      simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
        using he (r+2) (by omega))
    hL hK hJI hH hG hF hE hbinary
  have ha2 : a 2 = 6+eta := htail
  have he0 : emit (s 0) (a 0) (t 0).high = a 1 := by
    simpa only [Nat.reduceAdd] using he 0 (by decide)
  have he1 : emit (s 1) (a 1) (t 1).high = a 2 := by
    simpa only [Nat.reduceAdd] using he 1 (by decide)
  have hbound := two_growth_output_le_delay_sum
    (s 0) (t 0) (s 1) (t 1) (a 0) (a 1) (a 2)
    (ht 1 (by decide)) he0 he1 hR hP
  omega

#print axioms binary_tail_complementary_ports_force_six_add_eta
#print axioms binary_tail_complementary_delay_sum_lower_bound

/-- The alternate L/K ports (one/one and one/zero) force L input ten plus eta. -/
theorem binary_tail_outer_one_one_forces_ten_add_eta
    (s t : Nat → State) (a : Nat → Nat) (eta : Nat) (heta : eta ≤ 1)
    (ht : ∀ r, r < 8 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 8 → emit (s r) (a r) (t r).high = a (r+1))
    (hL : (s 0).overflow = 0 ∧ (s 0).low = 1 ∧ (s 0).high = 1)
    (hK : (s 1).overflow = 0 ∧ (s 1).low = 1 ∧ (s 1).high = 0)
    (hJ : (s 2).overflow = 0 ∧ (s 2).low = 0 ∧ (s 2).high = 0)
    (hI : (s 3).overflow = 0 ∧ (s 3).low = 1 ∧ (s 3).high = 1)
    (hH : (s 4).overflow = 1 ∧ (s 4).low = 1 ∧
      (s 4).high = eta ∧ (s 4).delay.toNat = 8+eta)
    (hG : (s 5).overflow = 0 ∧ (s 5).low = 1 ∧ (s 5).high = 1)
    (hF : (s 6).overflow = 1 ∧ (s 6).low = 1 ∧
      (s 6).high = 1 ∧ (s 6).delay.toNat = 0)
    (hE : (s 7).overflow = 0 ∧ (s 7).low = 0 ∧ (s 7).high = 0)
    (hbinary : a 8 = 0 ∨ a 8 = 11) :
    a 0 = 10+eta := by
  have he0 : emit (s 0) (a 0) (t 0).high = a 1 := by
    simpa only [Nat.reduceAdd] using he 0 (by decide)
  have he1 : emit (s 1) (a 1) (t 1).high = a 2 := by
    simpa only [Nat.reduceAdd] using he 1 (by decide)
  have he2 : emit (s 2) (a 2) (t 2).high = a 3 := by
    simpa only [Nat.reduceAdd] using he 2 (by decide)
  have he3 : emit (s 3) (a 3) (t 3).high = a 4 := by
    simpa only [Nat.reduceAdd] using he 3 (by decide)
  have he4 : emit (s 4) (a 4) (t 4).high = a 5 := by
    simpa only [Nat.reduceAdd] using he 4 (by decide)
  have he5 : emit (s 5) (a 5) (t 5).high = a 6 := by
    simpa only [Nat.reduceAdd] using he 5 (by decide)
  have he6 : emit (s 6) (a 6) (t 6).high = a 7 := by
    simpa only [Nat.reduceAdd] using he 6 (by decide)
  have he7 : emit (s 7) (a 7) (t 7).high = a 8 := by
    simpa only [Nat.reduceAdd] using he 7 (by decide)
  have ha5 := terminal_three_inputs (s 5) (s 6) (s 7)
    (t 5) (t 6) (t 7) (a 5) (a 6) (a 7) (a 8)
    (ht 5 (by decide)) (ht 6 (by decide)) (ht 7 (by decide))
    he5 he6 he7 hG hF hE hbinary
  have ht4 := ht 4 (by decide)
  have hb4 : (t 4).high ≤ 1 := ht4.2.2.1
  have hbound4 : a 4 ≤ 18 := ht4.1
  have hq4 : (a 4 + (t 4).high) / 10 = eta :=
    ht4.2.2.2.1.trans hH.2.2.1
  have hhem : a 5 = (a 4 + 1) % 10 + (8+eta) := by
    simpa only [emit,hH.1,Nat.one_ne_zero,if_false,hH.2.1,hH.2.2.2]
      using he4.symm
  have hm4 := Nat.mod_add_div (a 4 + 1) 10
  have hfloor4 : (a 4 + 1) / 10 ≤ 1 := by omega
  have ha4 :
      (eta = 0 ∧ (a 4 = 5 ∨ a 4 = 7)) ∨
      (eta = 1 ∧ (a 4 = 14 ∨ a 4 = 16)) := by
    have hcases : eta = 0 ∨ eta = 1 := by omega
    rcases hcases with h0 | h1
    · left
      constructor
      · exact h0
      · omega
    · right
      constructor
      · exact h1
      · omega
  have ht3 := ht 3 (by decide)
  have hb3 : (t 3).high ≤ 1 := ht3.2.2.1
  have hbound3 : a 3 ≤ 18 := ht3.1
  have hq3 : (a 3 + (t 3).high) / 10 = 1 :=
    ht3.2.2.2.1.trans hI.2.2
  have hge3 : 9 ≤ a 3 := by omega
  have hiem : a 4 = (a 3 + 1) % 10 + (a 3 + (t 3).high) % 10 := by
    simpa only [emit,hI.1,if_true,hI.2.1] using he3.symm
  have hne3 : a 3 ≠ 9 := by
    intro h9
    have hb31 : (t 3).high = 1 := by omega
    have ha40 : a 4 = 0 := by
      simpa only [h9,hb31,Nat.reduceAdd,Nat.reduceMod] using hiem
    omega
  have hfloor3 : (a 3 + 1) / 10 = 1 := by omega
  have hm30 := Nat.mod_add_div (a 3 + 1) 10
  have hm31 := Nat.mod_add_div (a 3 + (t 3).high) 10
  rw [hfloor3] at hm30
  rw [hq3] at hm31
  have ha3 :
      (eta = 0 ∧ (a 3 = 12 ∨ a 3 = 13)) ∨
      (eta = 1 ∧ (a 3 = 16 ∨ a 3 = 17)) := by omega
  have hj := zero_zero_image (s 2) (t 2) (a 2) (a 3)
    (ht 2 (by decide)) he2 hJ.1 hJ.2.1 hJ.2.2
  have hb2 : (t 2).high ≤ 1 := (ht 2 (by decide)).2.2.1
  have ha2 : a 2 = 6 + 2*eta := by omega
  have hk := one_zero_nonexceptional_image (s 1) (t 1) (a 1) (a 2)
    (ht 1 (by decide)) he1 hK.1 hK.2.1 hK.2.2 (by omega) (by omega)
  have hb1 : (t 1).high ≤ 1 := (ht 1 (by decide)).2.2.1
  have ha1 : a 1 = 2+eta := by omega
  have ht0 := ht 0 (by decide)
  have hb0 : (t 0).high ≤ 1 := ht0.2.2.1
  have hbound0 : a 0 ≤ 18 := ht0.1
  have hq0 : (a 0 + (t 0).high) / 10 = 1 := ht0.2.2.2.1.trans hL.2.2
  have hlm : a 1 = (a 0 + 1) % 10 + (a 0 + (t 0).high) % 10 := by
    simpa only [emit,hL.1,if_true,hL.2.1] using he0.symm
  have hne0 : a 0 ≠ 9 := by
    intro h9
    have hb01 : (t 0).high = 1 := by omega
    have ha10 : a 1 = 0 := by
      simpa only [h9,hb01,Nat.reduceAdd,Nat.reduceMod] using hlm
    omega
  have hfloor0 : (a 0 + 1) / 10 = 1 := by omega
  have hm00 := Nat.mod_add_div (a 0 + 1) 10
  have hm01 := Nat.mod_add_div (a 0 + (t 0).high) 10
  rw [hfloor0] at hm00
  rw [hq0] at hm01
  omega

/-- Any preceding growing P row must have delay at least one plus eta
when the retained L low/high ports are both one. -/
theorem binary_tail_outer_one_one_delay_lower_bound
    (s t : Nat → State) (a : Nat → Nat) (eta : Nat) (heta : eta ≤ 1)
    (ht : ∀ r, r < 9 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 9 → emit (s r) (a r) (t r).high = a (r+1))
    (hP : (s 0).overflow = 1)
    (hL : (s 1).overflow = 0 ∧ (s 1).low = 1 ∧ (s 1).high = 1)
    (hK : (s 2).overflow = 0 ∧ (s 2).low = 1 ∧ (s 2).high = 0)
    (hJ : (s 3).overflow = 0 ∧ (s 3).low = 0 ∧ (s 3).high = 0)
    (hI : (s 4).overflow = 0 ∧ (s 4).low = 1 ∧ (s 4).high = 1)
    (hH : (s 5).overflow = 1 ∧ (s 5).low = 1 ∧
      (s 5).high = eta ∧ (s 5).delay.toNat = 8+eta)
    (hG : (s 6).overflow = 0 ∧ (s 6).low = 1 ∧ (s 6).high = 1)
    (hF : (s 7).overflow = 1 ∧ (s 7).low = 1 ∧
      (s 7).high = 1 ∧ (s 7).delay.toNat = 0)
    (hE : (s 8).overflow = 0 ∧ (s 8).low = 0 ∧ (s 8).high = 0)
    (hbinary : a 9 = 0 ∨ a 9 = 11) :
    1+eta ≤ (s 0).delay.toNat := by
  have htail := binary_tail_outer_one_one_forces_ten_add_eta
    (fun r => s (r+1)) (fun r => t (r+1)) (fun r => a (r+1))
    eta heta
    (by intro r hr; exact ht (r+1) (by omega))
    (by
      intro r hr
      simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
        using he (r+1) (by omega))
    hL hK hJ hI hH hG hF hE hbinary
  have ha1 : a 1 = 10+eta := htail
  have he0 : a 1 = (a 0 + (s 0).low) % 10 + (s 0).delay.toNat := by
    simpa only [emit,hP,Nat.one_ne_zero,if_false,Nat.reduceAdd]
      using (he 0 (by decide)).symm
  have hrem := Nat.mod_lt (a 0 + (s 0).low) (by decide : 0 < 10)
  omega

#print axioms binary_tail_outer_one_one_forces_ten_add_eta
#print axioms binary_tail_outer_one_one_delay_lower_bound

/-- The retained double one/zero outer ports admit no coupled binary
tail. This is a necessary-column contradiction, with every original
transition and emission kept as an explicit premise. -/
theorem binary_tail_double_one_zero_impossible
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 8 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 8 → emit (s r) (a r) (t r).high = a (r+1))
    (hL : (s 0).overflow = 0 ∧ (s 0).low = 1 ∧ (s 0).high = 0)
    (hK : (s 1).overflow = 0 ∧ (s 1).low = 1 ∧ (s 1).high = 0)
    (hJ : (s 2).overflow = 0 ∧ (s 2).low = 0 ∧ (s 2).high = 0)
    (hI : (s 3).overflow = 0 ∧ (s 3).low = 1 ∧ (s 3).high = 0)
    (hH : (s 4).overflow = 1 ∧ (s 4).low = 0 ∧
      (s 4).high = 0 ∧ (s 4).delay.toNat = 9)
    (hG : (s 5).overflow = 0 ∧ (s 5).low = 1 ∧ (s 5).high = 1)
    (hF : (s 6).overflow = 1 ∧ (s 6).low = 1 ∧
      (s 6).high = 1 ∧ (s 6).delay.toNat = 0)
    (hE : (s 7).overflow = 0 ∧ (s 7).low = 0 ∧ (s 7).high = 0)
    (hbinary : a 8 = 0 ∨ a 8 = 11) :
    False := by
  have he0 : emit (s 0) (a 0) (t 0).high = a 1 := by
    simpa only [Nat.reduceAdd] using he 0 (by decide)
  have he1 : emit (s 1) (a 1) (t 1).high = a 2 := by
    simpa only [Nat.reduceAdd] using he 1 (by decide)
  have he2 : emit (s 2) (a 2) (t 2).high = a 3 := by
    simpa only [Nat.reduceAdd] using he 2 (by decide)
  have he3 : emit (s 3) (a 3) (t 3).high = a 4 := by
    simpa only [Nat.reduceAdd] using he 3 (by decide)
  have he4 : emit (s 4) (a 4) (t 4).high = a 5 := by
    simpa only [Nat.reduceAdd] using he 4 (by decide)
  have he5 : emit (s 5) (a 5) (t 5).high = a 6 := by
    simpa only [Nat.reduceAdd] using he 5 (by decide)
  have he6 : emit (s 6) (a 6) (t 6).high = a 7 := by
    simpa only [Nat.reduceAdd] using he 6 (by decide)
  have he7 : emit (s 7) (a 7) (t 7).high = a 8 := by
    simpa only [Nat.reduceAdd] using he 7 (by decide)
  have ha5 := terminal_three_inputs (s 5) (s 6) (s 7)
    (t 5) (t 6) (t 7) (a 5) (a 6) (a 7) (a 8)
    (ht 5 (by decide)) (ht 6 (by decide)) (ht 7 (by decide))
    he5 he6 he7 hG hF hE hbinary
  have ht4 := ht 4 (by decide)
  have hq4 : (a 4 + (t 4).high) / 10 = 0 :=
    ht4.2.2.2.1.trans hH.2.2.1
  have ha4lt : a 4 < 10 := by omega
  have hhem : a 5 = a 4 + 9 := by
    simpa only [emit,hH.1,Nat.one_ne_zero,if_false,hH.2.1,
      Nat.add_zero,Nat.mod_eq_of_lt ha4lt,hH.2.2.2] using he4.symm
  have ha4 : a 4 = 5 ∨ a 4 = 7 := by omega
  have hi := one_zero_nonexceptional_image (s 3) (t 3) (a 3) (a 4)
    (ht 3 (by decide)) he3 hI.1 hI.2.1 hI.2.2 (by omega) (by omega)
  have hb3 : (t 3).high ≤ 1 := (ht 3 (by decide)).2.2.1
  have ha3 : a 3 = 2 ∨ a 3 = 3 := by omega
  have hj := zero_zero_image (s 2) (t 2) (a 2) (a 3)
    (ht 2 (by decide)) he2 hJ.1 hJ.2.1 hJ.2.2
  have hb2 : (t 2).high ≤ 1 := (ht 2 (by decide)).2.2.1
  have ha2 : a 2 = 1 := by omega
  have hk := one_zero_nonexceptional_image (s 1) (t 1) (a 1) (a 2)
    (ht 1 (by decide)) he1 hK.1 hK.2.1 hK.2.2 (by omega) (by omega)
  have ha1 : a 1 = 0 := by omega
  have ht0 := ht 0 (by decide)
  have hq0 : (a 0 + (t 0).high) / 10 = 0 :=
    ht0.2.2.2.1.trans hL.2.2
  have ha0 : a 0 ≤ 9 := by omega
  have hlm : a 1 = (a 0 + 1) % 10 + (a 0 + (t 0).high) % 10 := by
    simpa only [emit,hL.1,if_true,hL.2.1] using he0.symm
  by_cases h9 : a 0 = 9
  · have hb0 : (t 0).high = 0 := by omega
    have ha19 : a 1 = 9 := by
      simpa only [h9,hb0,Nat.reduceAdd,Nat.reduceMod] using hlm
    omega
  · have hs0 : a 0 + 1 < 10 := by omega
    have hs1 : a 0 + (t 0).high < 10 := by omega
    rw [Nat.mod_eq_of_lt hs0,Nat.mod_eq_of_lt hs1] at hlm
    omega

#print axioms binary_tail_double_one_zero_impossible

private theorem delayed_nine_tail_H_inputs
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 8 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 8 → emit (s r) (a r) (t r).high = a (r+1))
    (hH : (s 4).overflow = 1 ∧ (s 4).low = 0 ∧
      (s 4).high = 0 ∧ (s 4).delay.toNat = 9)
    (hG : (s 5).overflow = 0 ∧ (s 5).low = 1 ∧ (s 5).high = 1)
    (hF : (s 6).overflow = 1 ∧ (s 6).low = 1 ∧
      (s 6).high = 1 ∧ (s 6).delay.toNat = 0)
    (hE : (s 7).overflow = 0 ∧ (s 7).low = 0 ∧ (s 7).high = 0)
    (hbinary : a 8 = 0 ∨ a 8 = 11) :
    a 4 = 5 ∨ a 4 = 7 := by
  have he5 : emit (s 5) (a 5) (t 5).high = a 6 := by
    simpa only [Nat.reduceAdd] using he 5 (by decide)
  have he6 : emit (s 6) (a 6) (t 6).high = a 7 := by
    simpa only [Nat.reduceAdd] using he 6 (by decide)
  have he7 : emit (s 7) (a 7) (t 7).high = a 8 := by
    simpa only [Nat.reduceAdd] using he 7 (by decide)
  have ha5 := terminal_three_inputs (s 5) (s 6) (s 7)
    (t 5) (t 6) (t 7) (a 5) (a 6) (a 7) (a 8)
    (ht 5 (by decide)) (ht 6 (by decide)) (ht 7 (by decide))
    he5 he6 he7 hG hF hE hbinary
  have hquot : (a 4 + (t 4).high) / 10 = 0 :=
    (ht 4 (by decide)).2.2.2.1.trans hH.2.2.1
  have hlt : a 4 < 10 := by omega
  have hem : a 5 = a 4 % 10 + 9 := by
    simpa only [emit,hH.1,Nat.one_ne_zero,if_false,hH.2.1,
      Nat.add_zero,hH.2.2.2,Nat.reduceAdd] using (he 4 (by decide)).symm
  rw [Nat.mod_eq_of_lt hlt] at hem
  omega

private theorem zero_one_ten_eleven_source
    (s t : State) (q c : Nat) (ht : Transition s q t)
    (he : emit s q t.high = c)
    (hg : s.overflow = 0) (hl : s.low = 0) (hh : s.high = 1)
    (hc : c = 10 ∨ c = 11) : q = 15 := by
  have hb : t.high ≤ 1 := ht.2.2.1
  have hbound : q ≤ 18 := ht.1
  have hquot : (q + t.high) / 10 = 1 := ht.2.2.2.1.trans hh
  have hge : 9 ≤ q := by omega
  have hem : c = q % 10 + (q + t.high) % 10 := by
    simpa only [emit,hg,if_true,hl,Nat.add_zero] using he.symm
  have hne : q ≠ 9 := by
    intro h9
    have hb1 : t.high = 1 := by omega
    have hc9 : c = 9 := by
      simpa only [h9,hb1,Nat.reduceAdd,Nat.reduceMod] using hem
    omega
  have hfloor : q / 10 = 1 := by omega
  have hm0 := Nat.mod_add_div q 10
  have hm1 := Nat.mod_add_div (q + t.high) 10
  rw [hfloor] at hm0
  rw [hquot] at hm1
  omega

private theorem one_one_two_three_source
    (s t : State) (q c : Nat) (ht : Transition s q t)
    (he : emit s q t.high = c)
    (hg : s.overflow = 0) (hl : s.low = 1) (hh : s.high = 1)
    (hc : c = 2 ∨ c = 3) : q = 10 ∨ q = 11 := by
  have hb : t.high ≤ 1 := ht.2.2.1
  have hbound : q ≤ 18 := ht.1
  have hquot : (q + t.high) / 10 = 1 := ht.2.2.2.1.trans hh
  have hge : 9 ≤ q := by omega
  have hem : c = (q + 1) % 10 + (q + t.high) % 10 := by
    simpa only [emit,hg,if_true,hl] using he.symm
  have hne : q ≠ 9 := by
    intro h9
    have hb1 : t.high = 1 := by omega
    have hc0 : c = 0 := by
      simpa only [h9,hb1,Nat.reduceAdd,Nat.reduceMod] using hem
    omega
  have hfloor : (q + 1) / 10 = 1 := by omega
  have hm0 := Nat.mod_add_div (q + 1) 10
  have hm1 := Nat.mod_add_div (q + t.high) 10
  rw [hfloor] at hm0
  rw [hquot] at hm1
  omega

/-- Exact L input for the retained double-high L/K tail. -/
theorem binary_tail_double_high_forces_fifteen
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 8 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 8 → emit (s r) (a r) (t r).high = a (r+1))
    (hL : (s 0).overflow = 0 ∧ (s 0).low = 0 ∧
      (s 0).high = 1)
    (hK : (s 1).overflow = 0 ∧ (s 1).low = 0 ∧
      (s 1).high = 1)
    (hJ : (s 2).overflow = 0 ∧ (s 2).low = 1 ∧
      (s 2).high = 0)
    (hI : (s 3).overflow = 0 ∧ (s 3).low = 0 ∧
      (s 3).high = 0)
    (hH : (s 4).overflow = 1 ∧ (s 4).low = 0 ∧
      (s 4).high = 0 ∧ (s 4).delay.toNat = 9)
    (hG : (s 5).overflow = 0 ∧ (s 5).low = 1 ∧
      (s 5).high = 1)
    (hF : (s 6).overflow = 1 ∧ (s 6).low = 1 ∧
      (s 6).high = 1 ∧ (s 6).delay.toNat = 0)
    (hE : (s 7).overflow = 0 ∧ (s 7).low = 0 ∧
      (s 7).high = 0)
    (hbinary : a 8 = 0 ∨ a 8 = 11) :
    a 0 = 15 := by
  have he0 : emit (s 0) (a 0) (t 0).high = a 1 := by
    simpa only [Nat.reduceAdd] using he 0 (by decide)
  have he1 : emit (s 1) (a 1) (t 1).high = a 2 := by
    simpa only [Nat.reduceAdd] using he 1 (by decide)
  have he2 : emit (s 2) (a 2) (t 2).high = a 3 := by
    simpa only [Nat.reduceAdd] using he 2 (by decide)
  have he3 : emit (s 3) (a 3) (t 3).high = a 4 := by
    simpa only [Nat.reduceAdd] using he 3 (by decide)
  have ha4 := delayed_nine_tail_H_inputs s t a ht he hH hG hF hE hbinary
  have hi := zero_zero_image (s 3) (t 3) (a 3) (a 4)
    (ht 3 (by decide)) he3 hI.1 hI.2.1 hI.2.2
  have hb3 : (t 3).high ≤ 1 := (ht 3 (by decide)).2.2.1
  have ha3 : a 3 = 2 ∨ a 3 = 3 := by omega
  have hj := one_zero_nonexceptional_image (s 2) (t 2) (a 2) (a 3)
    (ht 2 (by decide)) he2 hJ.1 hJ.2.1 hJ.2.2 (by omega) (by omega)
  have hb2 : (t 2).high ≤ 1 := (ht 2 (by decide)).2.2.1
  have ha2 : a 2 = 0 ∨ a 2 = 1 := by omega
  have hk := zero_one_small_image (s 1) (t 1) (a 1) (a 2)
    (ht 1 (by decide)) he1 hK.1 hK.2.1 hK.2.2 (by omega)
  have hb1 : (t 1).high ≤ 1 := (ht 1 (by decide)).2.2.1
  have ha1 : a 1 = 10 := by omega
  exact zero_one_ten_eleven_source (s 0) (t 0) (a 0) (a 1)
    (ht 0 (by decide)) he0 hL.1 hL.2.1 hL.2.2 (Or.inl ha1)

/-- The same preceding growing R/P rows bound R delay above. -/
theorem binary_tail_fifteen_R_delay_upper
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (hR : (s 0).overflow = 1)
    (hP : (s 1).overflow = 1 ∧ (s 1).low = 1 ∧
      (s 1).high = 0 ∧ (s 1).delay.toNat = 9)
    (hL : (s 2).overflow = 0 ∧ (s 2).low = 0 ∧
      (s 2).high = 1)
    (hK : (s 3).overflow = 0 ∧ (s 3).low = 0 ∧
      (s 3).high = 1)
    (hJ : (s 4).overflow = 0 ∧ (s 4).low = 1 ∧
      (s 4).high = 0)
    (hI : (s 5).overflow = 0 ∧ (s 5).low = 0 ∧
      (s 5).high = 0)
    (hH : (s 6).overflow = 1 ∧ (s 6).low = 0 ∧
      (s 6).high = 0 ∧ (s 6).delay.toNat = 9)
    (hG : (s 7).overflow = 0 ∧ (s 7).low = 1 ∧
      (s 7).high = 1)
    (hF : (s 8).overflow = 1 ∧ (s 8).low = 1 ∧
      (s 8).high = 1 ∧ (s 8).delay.toNat = 0)
    (hE : (s 9).overflow = 0 ∧ (s 9).low = 0 ∧
      (s 9).high = 0)
    (hbinary : a 10 = 0 ∨ a 10 = 11) :
    (s 0).delay.toNat ≤ 5 := by
  have htail := binary_tail_double_high_forces_fifteen
    (fun r => s (r+2)) (fun r => t (r+2)) (fun r => a (r+2))
    (by intro r hr; exact ht (r+2) (by omega))
    (by
      intro r hr
      simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
        using he (r+2) (by omega))
    hL hK hJ hI hH hG hF hE hbinary
  have ha2 : a 2 = 15 := htail
  have hquot : (a 1 + (t 1).high) / 10 = 0 :=
    (ht 1 (by decide)).2.2.2.1.trans hP.2.2.1
  have hlt : a 1 < 10 := by omega
  have hpe : a 2 = (a 1 + 1) % 10 + 9 := by
    simpa only [emit,hP.1,Nat.one_ne_zero,if_false,hP.2.1,
      hP.2.2.2,Nat.reduceAdd] using (he 1 (by decide)).symm
  have hm := Nat.mod_add_div (a 1 + 1) 10
  have ha1 : a 1 = 5 := by omega
  have hre : a 1 = (a 0 + (s 0).low) % 10 + (s 0).delay.toNat := by
    simpa only [emit,hR,Nat.one_ne_zero,if_false,Nat.reduceAdd]
      using (he 0 (by decide)).symm
  omega

/-- Exact L input for the retained high J tail. -/
theorem binary_tail_high_J_forces_seven
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 8 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 8 → emit (s r) (a r) (t r).high = a (r+1))
    (hL : (s 0).overflow = 0 ∧ (s 0).low = 0 ∧
      (s 0).high = 0)
    (hK : (s 1).overflow = 0 ∧ (s 1).low = 0 ∧
      (s 1).high = 1)
    (hJ : (s 2).overflow = 0 ∧ (s 2).low = 1 ∧
      (s 2).high = 1)
    (hI : (s 3).overflow = 0 ∧ (s 3).low = 1 ∧
      (s 3).high = 0)
    (hH : (s 4).overflow = 1 ∧ (s 4).low = 0 ∧
      (s 4).high = 0 ∧ (s 4).delay.toNat = 9)
    (hG : (s 5).overflow = 0 ∧ (s 5).low = 1 ∧
      (s 5).high = 1)
    (hF : (s 6).overflow = 1 ∧ (s 6).low = 1 ∧
      (s 6).high = 1 ∧ (s 6).delay.toNat = 0)
    (hE : (s 7).overflow = 0 ∧ (s 7).low = 0 ∧
      (s 7).high = 0)
    (hbinary : a 8 = 0 ∨ a 8 = 11) :
    a 0 = 7 := by
  have he0 : emit (s 0) (a 0) (t 0).high = a 1 := by
    simpa only [Nat.reduceAdd] using he 0 (by decide)
  have he1 : emit (s 1) (a 1) (t 1).high = a 2 := by
    simpa only [Nat.reduceAdd] using he 1 (by decide)
  have he2 : emit (s 2) (a 2) (t 2).high = a 3 := by
    simpa only [Nat.reduceAdd] using he 2 (by decide)
  have he3 : emit (s 3) (a 3) (t 3).high = a 4 := by
    simpa only [Nat.reduceAdd] using he 3 (by decide)
  have ha4 := delayed_nine_tail_H_inputs s t a ht he hH hG hF hE hbinary
  have hi := one_zero_nonexceptional_image (s 3) (t 3) (a 3) (a 4)
    (ht 3 (by decide)) he3 hI.1 hI.2.1 hI.2.2 (by omega) (by omega)
  have hb3 : (t 3).high ≤ 1 := (ht 3 (by decide)).2.2.1
  have ha3 : a 3 = 2 ∨ a 3 = 3 := by omega
  have ha2 := one_one_two_three_source (s 2) (t 2) (a 2) (a 3)
    (ht 2 (by decide)) he2 hJ.1 hJ.2.1 hJ.2.2 ha3
  have ha1 := zero_one_ten_eleven_source (s 1) (t 1) (a 1) (a 2)
    (ht 1 (by decide)) he1 hK.1 hK.2.1 hK.2.2 ha2
  have hl := zero_zero_image (s 0) (t 0) (a 0) (a 1)
    (ht 0 (by decide)) he0 hL.1 hL.2.1 hL.2.2
  have hb0 : (t 0).high ≤ 1 := (ht 0 (by decide)).2.2.1
  omega

/-- The same preceding growing R/P rows bound their delay sum below. -/
theorem binary_tail_seven_delay_sum_lower
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (hR : (s 0).overflow = 1)
    (hP : (s 1).overflow = 1 ∧ (s 1).low = 1 ∧
      (s 1).high = 1)
    (hL : (s 2).overflow = 0 ∧ (s 2).low = 0 ∧
      (s 2).high = 0)
    (hK : (s 3).overflow = 0 ∧ (s 3).low = 0 ∧
      (s 3).high = 1)
    (hJ : (s 4).overflow = 0 ∧ (s 4).low = 1 ∧
      (s 4).high = 1)
    (hI : (s 5).overflow = 0 ∧ (s 5).low = 1 ∧
      (s 5).high = 0)
    (hH : (s 6).overflow = 1 ∧ (s 6).low = 0 ∧
      (s 6).high = 0 ∧ (s 6).delay.toNat = 9)
    (hG : (s 7).overflow = 0 ∧ (s 7).low = 1 ∧
      (s 7).high = 1)
    (hF : (s 8).overflow = 1 ∧ (s 8).low = 1 ∧
      (s 8).high = 1 ∧ (s 8).delay.toNat = 0)
    (hE : (s 9).overflow = 0 ∧ (s 9).low = 0 ∧
      (s 9).high = 0)
    (hbinary : a 10 = 0 ∨ a 10 = 11) :
    7 ≤ (s 0).delay.toNat + (s 1).delay.toNat := by
  have htail := binary_tail_high_J_forces_seven
    (fun r => s (r+2)) (fun r => t (r+2)) (fun r => a (r+2))
    (by intro r hr; exact ht (r+2) (by omega))
    (by
      intro r hr
      simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
        using he (r+2) (by omega))
    hL hK hJ hI hH hG hF hE hbinary
  have ha2 : a 2 = 7 := htail
  have he0 : emit (s 0) (a 0) (t 0).high = a 1 := by
    simpa only [Nat.reduceAdd] using he 0 (by decide)
  have he1 : emit (s 1) (a 1) (t 1).high = a 2 := by
    simpa only [Nat.reduceAdd] using he 1 (by decide)
  have hb := two_growth_output_le_delay_sum
    (s 0) (t 0) (s 1) (t 1) (a 0) (a 1) (a 2)
    (ht 1 (by decide)) he0 he1 hR hP
  omega

#print axioms binary_tail_double_high_forces_fifteen
#print axioms binary_tail_fifteen_R_delay_upper
#print axioms binary_tail_high_J_forces_seven
#print axioms binary_tail_seven_delay_sum_lower


/-- Public exact-type alias for the original coupled G/F/E suffix forcing. -/
theorem terminal_three_inputs_public
    (g f e g' f' e' : State) (a b c d : Nat)
    (hgt : Transition g a g') (hft : Transition f b f')
    (het : Transition e c e')
    (hge : emit g a g'.high = b)
    (hfe : emit f b f'.high = c)
    (hee : emit e c e'.high = d)
    (hg : g.overflow = 0 ∧ g.low = 1 ∧ g.high = 1)
    (hf : f.overflow = 1 ∧ f.low = 1 ∧ f.high = 1 ∧ f.delay.toNat = 0)
    (he : e.overflow = 0 ∧ e.low = 0 ∧ e.high = 0)
    (hd : d = 0 ∨ d = 11) :
    a = 14 ∨ a = 16 := by
  exact terminal_three_inputs g f e g' f' e' a b c d
    hgt hft het hge hfe hee hg hf he hd

#print axioms terminal_three_inputs_public
end Direct196Overflow.AZeroBinaryTailForcing
