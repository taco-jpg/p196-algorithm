import P196.Direct196Overflow.AZeroNineRunParity

/-!
The original full column after the first G4 reset is classified
without assuming additional folded-centre room. The reset Hbalance0
and exact G00/F110/E00 tail permit only G4 or G7, with correlated
next H balance and all next suffix ports retained.
-/
namespace Direct196Overflow.AZeroBalanceZeroNext
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroNineBalance
open Direct196Overflow.AZeroNineRunSuffix
open Direct196Overflow.AZeroNineRunFour
open Direct196Overflow.AZeroNineRunParity
set_option autoImplicit false
set_option Elab.async false

def ZeroTailNext (s t : Nat → State) (a : Nat → Nat) : Prop :=
  a 0 = a 1+9*(s 0).high ∧
  ((t 0).overflow = 1 ∧ (t 0).low = (s 0).high ∧
    (t 0).low ≤ 1 ∧ (t 0).high ≤ 1 ∧
    (t 0).delay.toNat+(t 0).low = a 1+(t 0).high) ∧
  ((a 1 = 4 ∧ a 2 = 9 ∧ a 3 = 0 ∧ a 4 = 0 ∧
      ((t 1).overflow = 0 ∧ (t 1).low = 0 ∧ (t 1).high = 1) ∧
      ((t 2).overflow = 1 ∧ (t 2).low = 1 ∧
        (t 2).high = 1 ∧ (t 2).delay.toNat = 0) ∧
      ((t 3).overflow = 0 ∧ (t 3).low = 0 ∧ (t 3).high = 0)) ∨
    (a 1 = 7 ∧ a 2 = 14 ∧ a 3 = 5 ∧ a 4 = 11 ∧
      ((t 1).overflow = 0 ∧ (t 1).low = 0 ∧ (t 1).high = 0) ∧
      ((t 2).overflow = 1 ∧ (t 2).low = 1 ∧
        (t 2).delay.toNat = 4+(t 2).high) ∧
      ((t 3).overflow = 0 ∧ (t 3).low = 0 ∧ (t 3).high = 1)))

private theorem zero_tail_scalar
    (g f e d bg bf be : Nat)
    (hf : f ≤ 18) (hbg : bg ≤ 1) (hbf : bf ≤ 1) (hbe : be ≤ 1)
    (hgq : (g+bg)/10 = 0) (hfq : (f+bf)/10 = 1)
    (heq : (e+be)/10 = 0)
    (hge : g%10+(g+bg)%10 = f)
    (hfe : (f+1)%10 = e)
    (hee : e%10+(e+be)%10 = d)
    (hd : d = 0 ∨ d = 11) :
    (g = 4 ∧ f = 9 ∧ e = 0 ∧ d = 0 ∧ bg = 1 ∧ bf = 1 ∧ be = 0) ∨
    (g = 7 ∧ f = 14 ∧ e = 5 ∧ d = 11 ∧ bg = 0 ∧ be = 1) := by
  have hgl : g < 10 := by omega
  have hgbl : g+bg < 10 := by omega
  have hel : e < 10 := by omega
  have hebl : e+be < 10 := by omega
  rw [Nat.mod_eq_of_lt hgl,Nat.mod_eq_of_lt hgbl] at hge
  rw [Nat.mod_eq_of_lt hel,Nat.mod_eq_of_lt hebl] at hee
  rcases hd with hd0 | hd11
  · have he0 : e = 0 := by omega
    have hf9 : f = 9 := by omega
    exact Or.inl ⟨by omega,hf9,he0,hd0,by omega,by omega,by omega⟩
  · have he5 : e = 5 := by omega
    have hf14 : f = 14 := by omega
    exact Or.inr ⟨by omega,hf14,he5,hd11,by omega,by omega⟩

theorem balance_zero_binary_tail_next_cases :
    ∀ (s t : Nat → State) (a : Nat → Nat)
    (_ht : ∀ r, r < 4 → Transition (s r) (a r) (t r))
    (_he : ∀ r, r < 4 → emit (s r) (a r) (t r).high = a (r+1))
    (_hH : (s 0).overflow = 1) (_hl : (s 0).low ≤ 1)
    (_hbalance : (s 0).delay.toNat+(s 0).low = (s 0).high)
    (_hG : (s 1).overflow = 0 ∧ (s 1).low = 0 ∧ (s 1).high = 0)
    (_hF : (s 2).overflow = 1 ∧ (s 2).low = 1 ∧
      (s 2).high = 1 ∧ (s 2).delay.toNat = 0)
    (_hE : (s 3).overflow = 0 ∧ (s 3).low = 0 ∧ (s 3).high = 0)
    (_hbinary : a 4 = 0 ∨ a 4 = 11), ZeroTailNext s t a := by
  intro s t a ht he hH hl hbalance hG hF hE hbinary
  have hcases := zero_tail_scalar
    (a 1) (a 2) (a 3) (a 4) (t 1).high (t 2).high (t 3).high
    (ht 2 (by decide)).1
    (ht 1 (by decide)).2.2.1 (ht 2 (by decide)).2.2.1
    (ht 3 (by decide)).2.2.1
    (by simpa only [hG.2.2] using (ht 1 (by decide)).2.2.2.1)
    (by simpa only [hF.2.2.1] using (ht 2 (by decide)).2.2.2.1)
    (by simpa only [hE.2.2] using (ht 3 (by decide)).2.2.2.1)
    (by simpa only [emit,hG.1,if_true,hG.2.1,Nat.add_zero]
      using he 1 (by decide))
    (by simpa only [emit,hF.1,Nat.one_ne_zero,if_false,hF.2.1,
        hF.2.2.2,Nat.add_zero] using he 2 (by decide))
    (by simpa only [emit,hE.1,if_true,hE.2.1,Nat.add_zero]
      using he 3 (by decide))
    hbinary
  have no : ∀ r, r < 4 → (t r).overflow = (s r).overflow := by
    intro r hr
    have hx := congrArg State.overflow (ht r hr).2.2.2.2
    simpa only [nextState] using hx
  have nl : ∀ r, r < 4 → (t r).low = (a r+(s r).low)/10 := by
    intro r hr
    have hx := congrArg State.low (ht r hr).2.2.2.2
    simpa only [nextState] using hx
  have nd : ∀ r, r < 4 → (s r).overflow = 1 →
      (t r).delay.toNat = (a r+(t r).high)%10 := by
    intro r hr hg
    have hx := congrArg (fun v : State => v.delay.toNat) (ht r hr).2.2.2.2
    simpa [nextState,hg] using hx
  have hem : (a 0+(s 0).low)%10+(s 0).delay.toNat = a 1 := by
    simpa only [emit,hH,Nat.one_ne_zero,if_false] using he 0 (by decide)
  have hn := bounded_output_balance
    (a 0) (t 0).high (s 0).low (s 0).high (s 0).delay.toNat 0 (a 1)
    (ht 0 (by decide)).1 (ht 0 (by decide)).2.2.1 hl
    (ht 0 (by decide)).2.2.2.1
    (by simpa only [Nat.zero_add] using hbalance) hem (by omega)
    (by rcases hcases with h | h <;> omega)
  have hinput : a 0 = a 1+9*(s 0).high := by
    have hm := Nat.mod_add_div (a 0+(s 0).low) 10
    rw [hn.1] at hm
    omega
  have hhi : (s 0).high ≤ 1 := by
    have ha := (ht 0 (by decide)).1
    have hb := (ht 0 (by decide)).2.2.1
    have hq := (ht 0 (by decide)).2.2.2.1
    omega
  have hlow : (t 0).low = (s 0).high :=
    (nl 0 (by decide)).trans hn.1
  have hnext : (t 0).delay.toNat+(t 0).low = a 1+(t 0).high := by
    have hx := hn.2
    rw [← nd 0 (by decide) hH,← nl 0 (by decide)] at hx
    simpa only [Nat.add_zero] using hx
  refine ⟨hinput,⟨(no 0 (by decide)).trans hH,hlow,by omega,
    (ht 0 (by decide)).2.2.1,hnext⟩,?_⟩
  rcases hcases with ⟨g4,f9,e0,d0,bg1,bf1,be0⟩ |
    ⟨g7,f14,e5,d11,bg0,be1⟩
  · apply Or.inl
    refine ⟨g4,f9,e0,d0,
      ⟨(no 1 (by decide)).trans hG.1,?_,bg1⟩,
      ⟨(no 2 (by decide)).trans hF.1,?_,bf1,?_⟩,
      ⟨(no 3 (by decide)).trans hE.1,?_,be0⟩⟩
    · simpa only [g4,hG.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using nl 1 (by decide)
    · simpa only [f9,hF.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using nl 2 (by decide)
    · simpa only [f9,bf1,Nat.reduceAdd,Nat.reduceMod]
        using nd 2 (by decide) hF.1
    · simpa only [e0,hE.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using nl 3 (by decide)
  · apply Or.inr
    refine ⟨g7,f14,e5,d11,
      ⟨(no 1 (by decide)).trans hG.1,?_,bg0⟩,
      ⟨(no 2 (by decide)).trans hF.1,?_,?_⟩,
      ⟨(no 3 (by decide)).trans hE.1,?_,be1⟩⟩
    · simpa only [g7,hG.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using nl 1 (by decide)
    · simpa only [f14,hF.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using nl 2 (by decide)
    · have hd := nd 2 (by decide) hF.1
      have hb := (ht 2 (by decide)).2.2.1
      rw [f14] at hd
      omega
    · simpa only [e5,hE.2.1,Nat.reduceAdd,Nat.reduceDiv]
        using nl 3 (by decide)

theorem actual_first_four_has_even_prefix_and_next_cases :
    ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hwidth : W 7 = W 6+1)
    (_hmin : ∀ r, 6 ≤ r → r < 11 → W 6 ≤ W r)
    (_hsize : 3 ≤ W 6)
    (_hroom : 2*j ≤ W 6)
    (_hg : (actualState (W 6) (q 6) j).overflow = 1)
    (_hbalance : (actualState (W 6) (q 6) j).delay.toNat+
      (actualState (W 6) (q 6) j).low =
        4+(actualState (W 6) (q 6) j).high)
    (_htail : TailPorts W q j)
    (_hbinary : ∀ i, i < W 10 → q 10 i = 0 ∨ q 10 i = 11),
    ∃ k, j ≤ k ∧ 2*k < W 6 ∧ q 7 k = 4 ∧
      (∀ i, j ≤ i → i < k → q 7 i = 9) ∧ (k-j)%2 = 0 ∧ TailPorts W q k ∧
      (actualState (W 6) (q 6) k).delay.toNat+
        (actualState (W 6) (q 6) k).low =
          4+(actualState (W 6) (q 6) k).high
      ∧ ExitReset W q k ∧
      ZeroTailNext
        (fun r => actualState (W (r+6)) (q (r+6)) (k+1))
        (fun r => actualState (W (r+6)) (q (r+6)) ((k+1)+1))
        (fun r => q (r+6) (k+1)) := by
  intro W q j ha hcols hwidth hmin hsize hroom hg hbalance htail hbinary
  obtain ⟨k,hjk,hkr,hfour,hprefix,heven,htk,hbal,hreset⟩ :=
    actual_first_non_nine_four_even_reset W q j ha hcols
      hwidth hmin hsize hroom hg hbalance htail hbinary
  have hfit : ∀ r, 6 ≤ r → r < 11 → k+1 < W r := by
    intro r hr hrl
    have hm := hmin r hr hrl
    omega
  have ht : ∀ r, r < 4 →
      Transition (actualState (W (r+6)) (q (r+6)) (k+1))
        (q (r+6) (k+1))
        (actualState (W (r+6)) (q (r+6)) ((k+1)+1)) := by
    intro r hr
    exact actual_transition_full (W (r+6)) (q (r+6))
      (ha (r+6) (by omega)) (k+1) (hfit (r+6) (by omega) (by omega))
  have he : ∀ r, r < 4 →
      emit (actualState (W (r+6)) (q (r+6)) (k+1))
        (q (r+6) (k+1))
        (actualState (W (r+6)) (q (r+6)) ((k+1)+1)).high =
          q ((r+1)+6) (k+1) := by
    intro r hr
    have hx := hfit (r+6) (by omega) (by omega)
    have hy := hfit ((r+6)+1) (by omega) (by omega)
    have hz := (actual_emit_full (W (r+6)) (q (r+6))
      (ha (r+6) (by omega)) (k+1) hx).trans
        (hcols (r+6) (by omega) (k+1) hy).symm
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hz
  have hH := hreset.2.1
  have hzero : ZeroTailNext
      (fun r => actualState (W (r+6)) (q (r+6)) (k+1))
      (fun r => actualState (W (r+6)) (q (r+6)) ((k+1)+1))
      (fun r => q (r+6) (k+1)) :=
    balance_zero_binary_tail_next_cases
      (fun r => actualState (W (r+6)) (q (r+6)) (k+1))
      (fun r => actualState (W (r+6)) (q (r+6)) ((k+1)+1))
      (fun r => q (r+6) (k+1)) ht he hH.1 hH.2.1 hH.2.2.2
      hreset.2.2.1 hreset.2.2.2.1 hreset.2.2.2.2.1
      (hbinary (k+1) (hfit 10 (by decide) (by decide)))
  exact ⟨k,hjk,hkr,hfour,hprefix,heven,htk,hbal,hreset,hzero⟩

#print axioms balance_zero_binary_tail_next_cases
#print axioms actual_first_four_has_even_prefix_and_next_cases
end Direct196Overflow.AZeroBalanceZeroNext
