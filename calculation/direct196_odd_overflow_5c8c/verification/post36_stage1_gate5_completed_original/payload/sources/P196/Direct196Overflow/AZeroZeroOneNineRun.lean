import P196.Direct196Overflow.AZeroZeroOneNineBalance
import P196.Direct196Overflow.AZeroZeroOneNineTail
import P196.Direct196Overflow.AZeroFullHighTrap
import P196.Direct196Overflow.AZeroZeroOneFullExit

/-!
A SAME G01 nine prefix carries the original G/F/E ports to its first exit.
The H balance alternates5/4; balance4 would create the existing H/G high
trap, so the first exit is14 at even distance and resets H to balance9.
The original folded-room endpoint is retained, and an additional full-width
endpoint derives its starting fit from the original nongrowing G row.
-/
namespace Direct196Overflow.AZeroZeroOneNineRun
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroNineBalance
open Direct196Overflow.AZeroZeroOneNineBalance
open Direct196Overflow.AZeroZeroOneNineTail
open Direct196Overflow.AZeroZeroOneFullExit
open Direct196Overflow.AZeroAbsorbingHigh
open Direct196Overflow.AZeroFullHighTrap
set_option autoImplicit false
set_option Elab.async false

def TailPorts (W : Nat → Nat) (q : Nat → Nat → Nat) (i : Nat) : Prop :=
  ZeroOneTail (fun r => actualState (W (r+7)) (q (r+7)) i)

def OneOneTail (s : Nat → State) : Prop :=
  ((s 0).overflow = 0 ∧ (s 0).low = 1 ∧ (s 0).high = 1) ∧
  ((s 1).overflow = 1 ∧ (s 1).low = 1 ∧ (s 1).high = 1 ∧
    (s 1).delay.toNat = 0) ∧
  ((s 2).overflow = 0 ∧ (s 2).low = 0 ∧ (s 2).high = 0)

private theorem next_low (s t : State) (x : Nat) (ht : Transition s x t) :
    t.low = (x+s.low)/10 := by
  have hx := congrArg State.low ht.2.2.2.2
  simpa only [nextState] using hx

private theorem next_growth (s t : State) (x : Nat) (ht : Transition s x t) :
    t.overflow = s.overflow := by
  have hx := congrArg State.overflow ht.2.2.2.2
  simpa only [nextState] using hx

private theorem next_delay (s t : State) (x : Nat)
    (ht : Transition s x t) (hg : s.overflow = 1) :
    t.delay.toNat = (x+t.high)%10 := by
  have hx := congrArg (fun v : State => v.delay.toNat) ht.2.2.2.2
  simpa [nextState,hg] using hx

private theorem balance_four_fourteen_scalar (x b lo hi d : Nat)
    (hx : x ≤ 18) (hb : b ≤ 1) (hl : lo ≤ 1) (hh : hi ≤ 1)
    (hq : (x+b)/10 = hi) (hbal : d+lo = 4+hi)
    (he : (x+lo)%10+d = 14) :
    x = 9 ∧ lo = 0 ∧ hi = 1 ∧ d = 5 ∧ b = 1 := by
  have hm := Nat.mod_lt (x+lo) (by decide : 0 < 10)
  have values : lo = 0 ∧ hi = 1 ∧ d = 5 := by omega
  rcases values with ⟨lo0,hi1,d5⟩
  have xr : x%10 = 9 := by
    simp only [lo0,Nat.add_zero,d5] at he
    omega
  have xd : x/10 ≤ 1 := by omega
  have xm := Nat.mod_add_div x 10
  have x9 : x = 9 := by omega
  exact ⟨x9,lo0,hi1,d5,by omega⟩

private theorem balance_four_fourteen_high_trap
    (s t g u : State) (x : Nat)
    (ht : Transition s x t) (he : emit s x t.high = 14)
    (hg : s.overflow = 1) (hl : s.low ≤ 1)
    (hbal : s.delay.toNat+s.low = 4+s.high)
    (hgt : Transition g 14 u) (hge : emit g 14 u.high = 9)
    (hgg : g.overflow = 0) (hgl : g.low = 0) :
    HighTrapped t u := by
  have hh : s.high ≤ 1 := by
    have cap := ht.1
    have bit := ht.2.2.1
    have quot := ht.2.2.2.1
    omega
  have hem : (x+s.low)%10+s.delay.toNat = 14 := by
    simpa only [emit,hg,Nat.one_ne_zero,if_false] using he
  obtain ⟨x9,lo0,_hi1,_d5,b1⟩ := balance_four_fourteen_scalar
    x t.high s.low s.high s.delay.toNat ht.1 ht.2.2.1 hl hh
    ht.2.2.2.1 hbal hem
  have tl : t.low = 0 := by
    have value := next_low s t x ht
    simpa only [x9,lo0,Nat.add_zero,Nat.reduceDiv] using value
  have td : t.delay.toNat = 0 := by
    have value := next_delay s t x ht hg
    simpa only [x9,b1,Nat.reduceAdd,Nat.reduceMod] using value
  have ug : u.high = 1 := by
    have bit := hgt.2.2.1
    have em : 4+(14+u.high)%10 = 9 := by
      simpa only [emit,hgg,if_true,hgl,Nat.add_zero,Nat.reduceMod] using hge
    have quot : (14+u.high)/10 = 1 := by omega
    have rem := Nat.mod_add_div (14+u.high) 10
    omega
  exact ⟨(next_growth s t x ht).trans hg,tl,b1,td,ug⟩

/-- The original growing output14 on balance5 has one coherent reset. -/
theorem growing_fourteen_balance_five
    (s t : State) (x : Nat)
    (ht : Transition s x t) (he : emit s x t.high = 14)
    (hg : s.overflow = 1) (hl : s.low ≤ 1)
    (hbal : s.delay.toNat+s.low = 5+s.high) :
    x = 9+9*s.high ∧ t.low = s.high ∧
      t.delay.toNat+t.low = 9+t.high := by
  have hem : (x+s.low)%10+s.delay.toNat = 14 := by
    simpa only [emit,hg,Nat.one_ne_zero,if_false] using he
  obtain ⟨hq,hr⟩ := bounded_output_balance x t.high s.low s.high
    s.delay.toNat 5 14 ht.1 ht.2.2.1 hl ht.2.2.2.1 hbal hem
      (by decide) (by decide)
  have nl : t.low = s.high := (next_low s t x ht).trans hq
  have nd := next_delay s t x ht hg
  have rem := Nat.mod_add_div (x+t.high) 10
  rw [ht.2.2.2.1] at rem
  rw [hq] at hr
  exact ⟨by omega,nl,by omega⟩

private theorem fourteen_tail_next
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 3 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 3 → emit (s r) (a r) (t r).high = a (r+1))
    (hp : ZeroOneTail s) (hn : a 0 = 14)
    (hb : a 3 = 0 ∨ a 3 = 11) : OneOneTail t := by
  have choices := zero_one_binary_tail_cases s t a ht he hp hb
  have vals : a 1 = 9 ∧ a 2 = 0 ∧ a 3 = 0 := by
    rcases choices with nine | fourteen | seventeen <;> omega
  obtain ⟨g,f,e⟩ := hp
  have gb := (ht 0 (by decide)).2.2.1
  have ge : 4+(14+(t 0).high)%10 = 9 := by
    simpa only [emit,g.1,if_true,g.2.1,hn,vals.1,
      Nat.add_zero,Nat.reduceMod] using he 0 (by decide)
  have gq : (14+(t 0).high)/10 = 1 := by omega
  have gr := Nat.mod_add_div (14+(t 0).high) 10
  have gh : (t 0).high = 1 := by omega
  have gl : (t 0).low = 1 := by
    have value := next_low (s 0) (t 0) (a 0) (ht 0 (by decide))
    simpa only [hn,g.2.1,Nat.add_zero,Nat.reduceDiv] using value
  have fb := (ht 1 (by decide)).2.2.1
  have fq := (ht 1 (by decide)).2.2.2.1.trans f.2.2.1
  have fh : (t 1).high = 1 := by omega
  have fl : (t 1).low = 1 := by
    have value := next_low (s 1) (t 1) (a 1) (ht 1 (by decide))
    simpa only [vals.1,f.2.1,Nat.reduceAdd,Nat.reduceDiv] using value
  have fd : (t 1).delay.toNat = 0 := by
    have value := next_delay (s 1) (t 1) (a 1) (ht 1 (by decide)) f.1
    simpa only [vals.1,fh,Nat.reduceAdd,Nat.reduceMod] using value
  have eb := (ht 2 (by decide)).2.2.1
  have es : (t 2).high < 10 := by omega
  have eh : (t 2).high = 0 := by
    have value : (a 2+0)%10+(a 2+(t 2).high)%10 = a 3 := by
      simpa only [emit,e.1,if_true,e.2.1] using he 2 (by decide)
    simpa only [vals.2.1,vals.2.2,Nat.add_zero,Nat.zero_add,
      Nat.zero_mod,Nat.mod_eq_of_lt es] using value
  have el : (t 2).low = 0 := by
    have value := next_low (s 2) (t 2) (a 2) (ht 2 (by decide))
    simpa only [vals.2.1,e.2.1,Nat.add_zero,Nat.zero_div] using value
  exact ⟨⟨(next_growth _ _ _ (ht 0 (by decide))).trans g.1,gl,gh⟩,
    ⟨(next_growth _ _ _ (ht 1 (by decide))).trans f.1,fl,fh,fd⟩,
    ⟨(next_growth _ _ _ (ht 2 (by decide))).trans e.1,el,eh⟩⟩

/-- The shared suffix/reset proof for a selected original full-width exit. -/
theorem selected_zero_one_exit_fourteen_even_reset
    (W : Nat → Nat) (q : Nat → Nat → Nat) (j k : Nat)
    (ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (hwidth : W 7 = W 6+1)
    (hmin : ∀ r, 6 ≤ r → r < 11 → W 6 ≤ W r)
    (hg : (actualState (W 6) (q 6) j).overflow = 1)
    (htail : TailPorts W q j)
    (hbinary : ∀ i, i < W 10 → q 10 i = 0 ∨ q 10 i = 11)
    (hjk : j ≤ k) (hk : k < W 6) (hneq : q 7 k ≠ 9)
    (hOriginalPrefix : ∀ i, j ≤ i → i < k → q 7 i = 9)
    (balances :
      (((k-j)%2 = 0 ∧ (actualState (W 6) (q 6) k).delay.toNat+
          (actualState (W 6) (q 6) k).low =
            5+(actualState (W 6) (q 6) k).high) ∨
       ((k-j)%2 = 1 ∧ (actualState (W 6) (q 6) k).delay.toNat+
          (actualState (W 6) (q 6) k).low =
            4+(actualState (W 6) (q 6) k).high))) :
    q 7 k = 14 ∧
      (∀ i, j ≤ i → i < k → q 7 i = 9) ∧
      (k-j)%2 = 0 ∧ TailPorts W q k ∧
      (actualState (W 6) (q 6) k).delay.toNat+
        (actualState (W 6) (q 6) k).low =
          5+(actualState (W 6) (q 6) k).high ∧
      q 6 k = 9+9*(actualState (W 6) (q 6) k).high ∧
      (actualState (W 6) (q 6) (k+1)).low =
        (actualState (W 6) (q 6) k).high ∧
      (actualState (W 6) (q 6) (k+1)).delay.toNat+
        (actualState (W 6) (q 6) (k+1)).low =
          9+(actualState (W 6) (q 6) (k+1)).high ∧
      OneOneTail (fun r => actualState (W (r+7)) (q (r+7)) (k+1)) := by
  have ht : ∀ i, i ≤ k → ∀ r, 6 ≤ r → r < 10 →
      Transition (actualState (W r) (q r) i) (q r i)
        (actualState (W r) (q r) (i+1)) := by
    intro i hi r lower upper
    have width := hmin r lower (by omega)
    exact actual_transition_full (W r) (q r) (ha r (by omega)) i (by omega)
  have he : ∀ i, i ≤ k → ∀ r, 6 ≤ r → r < 10 →
      emit (actualState (W r) (q r) i) (q r i)
        (actualState (W r) (q r) (i+1)).high = q (r+1) i := by
    intro i hi r lower upper
    have width := hmin r lower (by omega)
    have nextwidth := hmin (r+1) (by omega) (by omega)
    exact (actual_emit_full (W r) (q r) (ha r (by omega)) i (by omega)).trans
      (hcols r upper i (by omega)).symm
  have suffix : ∀ n, j+n ≤ k → TailPorts W q (j+n) := by
    intro n
    induction n with
    | zero =>
      intro _
      simpa only [Nat.add_zero] using htail
    | succ n ih =>
      intro bound
      have previous := ih (by omega)
      have advanced := nine_tail_preserves_zero_one_ports
        (fun r => actualState (W (r+7)) (q (r+7)) (j+n))
        (fun r => actualState (W (r+7)) (q (r+7)) ((j+n)+1))
        (fun r => q (r+7) (j+n))
        (by
          intro r hr
          exact ht (j+n) (by omega) (r+7) (by omega) (by omega))
        (by
          intro r hr
          have original := he (j+n) (by omega) (r+7) (by omega) (by omega)
          simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using original)
        previous (hOriginalPrefix (j+n) (by omega) (by omega))
        (hbinary (j+n) (by
          have width := hmin 10 (by decide) (by decide)
          omega))
      change TailPorts W q ((j+n)+1) at advanced
      simpa only [Nat.succ_eq_add_one,Nat.add_assoc] using advanced
  have endpoint_tail : TailPorts W q k := by
    have end_index : j+(k-j) = k := by omega
    have value := suffix (k-j) (by omega)
    simpa only [end_index] using value
  have htk : ∀ r, r < 3 →
      Transition (actualState (W (r+7)) (q (r+7)) k) (q (r+7) k)
        (actualState (W (r+7)) (q (r+7)) (k+1)) := by
    intro r hr
    exact ht k (Nat.le_refl _) (r+7) (by omega) (by omega)
  have hek : ∀ r, r < 3 →
      emit (actualState (W (r+7)) (q (r+7)) k) (q (r+7) k)
        (actualState (W (r+7)) (q (r+7)) (k+1)).high = q ((r+1)+7) k := by
    intro r hr
    have original := he k (Nat.le_refl _) (r+7) (by omega) (by omega)
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using original
  have binary : q 10 k = 0 ∨ q 10 k = 11 := by
    have width := hmin 10 (by decide) (by decide)
    exact hbinary k (by omega)
  have choices := zero_one_binary_tail_cases
    (fun r => actualState (W (r+7)) (q (r+7)) k)
    (fun r => actualState (W (r+7)) (q (r+7)) (k+1))
    (fun r => q (r+7) k) htk hek endpoint_tail binary
  have hgk : (actualState (W 6) (q 6) k).overflow = 1 := hg
  have hh : (actualState (W 6) (q 6) k).high ≤ 1 := by
    have original := ht k (Nat.le_refl _) 6 (by decide) (by decide)
    have cap := original.1
    have bit := original.2.2.1
    have quot := original.2.2.2.1
    omega
  have hl : (actualState (W 6) (q 6) k).low ≤ 1 := by
    simpa only [actualState] using
      carry_bounded (q 6) (W 6) (ha 6 (by decide)).2.2.1 k (by omega)
  have delay_bound : (actualState (W 6) (q 6) k).delay.toNat ≤ 6 := by
    rcases balances with even | odd <;> omega
  have hem : (q 6 k+(actualState (W 6) (q 6) k).low)%10+
      (actualState (W 6) (q 6) k).delay.toNat = q 7 k := by
    simpa only [emit,hgk,Nat.one_ne_zero,if_false] using
      he k (Nat.le_refl _) 6 (by decide) (by decide)
  have maximum : q 7 k ≤ 15 := by
    have residue := Nat.mod_lt (q 6 k+(actualState (W 6) (q 6) k).low)
      (by decide : 0 < 10)
    omega
  have numbers : q 7 k = 14 ∧ q 8 k = 9 ∧ q 9 k = 0 ∧ q 10 k = 0 := by
    rcases choices with nine | fourteen | seventeen
    · exact False.elim (hneq nine.1)
    · exact fourteen
    · have h17 : q 7 k = 17 := seventeen.1
      omega
  have even_balance : (k-j)%2 = 0 ∧
      (actualState (W 6) (q 6) k).delay.toNat+
        (actualState (W 6) (q 6) k).low =
          5+(actualState (W 6) (q 6) k).high := by
    rcases balances with even | odd
    · exact even
    · have trap := balance_four_fourteen_high_trap
        (actualState (W 6) (q 6) k) (actualState (W 6) (q 6) (k+1))
        (actualState (W 7) (q 7) k) (actualState (W 7) (q 7) (k+1))
        (q 6 k) (ht k (Nat.le_refl _) 6 (by decide) (by decide))
        ((he k (Nat.le_refl _) 6 (by decide) (by decide)).trans numbers.1)
        hgk hl odd.2
        (by simpa only [numbers.1] using
          ht k (Nat.le_refl _) 7 (by decide) (by decide))
        (by simpa only [numbers.1,numbers.2.1] using
          he k (Nat.le_refl _) 7 (by decide) (by decide))
        endpoint_tail.1.1 endpoint_tail.1.2.1
      exact False.elim ((physical_successor_avoids_high_trap_full
        (q 6) (q 7) (W 6) (W 7) (k+1)
        (ha 6 (by decide)) (ha 7 (by decide)) (by omega)
        (by
          intro i hi
          exact (hcols 6 (by decide) i (by
            change i < W 7
            omega)).symm)) trap)
  have reset := growing_fourteen_balance_five
    (actualState (W 6) (q 6) k) (actualState (W 6) (q 6) (k+1))
    (q 6 k) (ht k (Nat.le_refl _) 6 (by decide) (by decide))
    ((he k (Nat.le_refl _) 6 (by decide) (by decide)).trans numbers.1)
    hgk hl even_balance.2
  have next_tail := fourteen_tail_next
    (fun r => actualState (W (r+7)) (q (r+7)) k)
    (fun r => actualState (W (r+7)) (q (r+7)) (k+1))
    (fun r => q (r+7) k) htk hek endpoint_tail numbers.1 binary
  exact ⟨numbers.1,hOriginalPrefix,even_balance.1,endpoint_tail,
    even_balance.2,reset.1,reset.2.1,reset.2.2,next_tail⟩


/-- The SAME first non9 G coefficient is14 at even distance.
All original suffix ports are transported through every preceding nine. -/
theorem actual_first_zero_one_fourteen_even_reset
    (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (hwidth : W 7 = W 6+1)
    (hmin : ∀ r, 6 ≤ r → r < 11 → W 6 ≤ W r)
    (hsize : 3 ≤ W 6) (hroom : 2*j ≤ W 6)
    (hg : (actualState (W 6) (q 6) j).overflow = 1)
    (hbalance : (actualState (W 6) (q 6) j).delay.toNat+
      (actualState (W 6) (q 6) j).low =
        5+(actualState (W 6) (q 6) j).high)
    (htail : TailPorts W q j)
    (hbinary : ∀ i, i < W 10 → q 10 i = 0 ∨ q 10 i = 11) :
    ∃ k, j ≤ k ∧ 2*k ≤ W 6 ∧ q 7 k = 14 ∧
      (∀ i, j ≤ i → i < k → q 7 i = 9) ∧
      (k-j)%2 = 0 ∧ TailPorts W q k ∧
      (actualState (W 6) (q 6) k).delay.toNat+
        (actualState (W 6) (q 6) k).low =
          5+(actualState (W 6) (q 6) k).high ∧
      q 6 k = 9+9*(actualState (W 6) (q 6) k).high ∧
      (actualState (W 6) (q 6) (k+1)).low =
        (actualState (W 6) (q 6) k).high ∧
      (actualState (W 6) (q 6) (k+1)).delay.toNat+
        (actualState (W 6) (q 6) (k+1)).low =
          9+(actualState (W 6) (q 6) (k+1)).high ∧
      OneOneTail (fun r => actualState (W (r+7)) (q (r+7)) (k+1)) := by
  have hAg : Admissible (W 6+1) (q 7) := by
    rw [← hwidth]
    exact ha 7 (by decide)
  have hcg : ∀ i, i < W 6+1 →
      q 7 i = nextColumns (q 6) (W 6) i := by
    intro i hi
    exact hcols 6 (by decide) i (by
      change i < W 7
      simpa only [hwidth] using hi)
  have hgl : (actualState (W 6+1) (q 7) j).low = 0 := by
    rw [← hwidth]
    exact htail.1.2.1
  have hgh : (actualState (W 6+1) (q 7) j).high = 1 := by
    rw [← hwidth]
    exact htail.1.2.2
  obtain ⟨k,hjk,hkr,_hkl,_hkh,hneq,hOriginalPrefix,balances⟩ :=
    actual_first_zero_one_exit_balance_five_parity (q 6) (q 7) (W 6) j
      (ha 6 (by decide)) hAg hcg hroom hg hbalance hgl hgh
  have finish := selected_zero_one_exit_fourteen_even_reset W q j k
    ha hcols hwidth hmin hg htail hbinary hjk (by omega) hneq hOriginalPrefix balances
  exact ⟨k,hjk,hkr,finish⟩

/-- A SAME first G14/reset with no starting fit, source-size, or folded-room premise. -/
theorem actual_first_zero_one_full_fourteen_even_reset
    (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (hwidth : W 7 = W 6+1)
    (hmin : ∀ r, 6 ≤ r → r < 11 → W 6 ≤ W r)
    (hg : (actualState (W 6) (q 6) j).overflow = 1)
    (hbalance : (actualState (W 6) (q 6) j).delay.toNat+
      (actualState (W 6) (q 6) j).low =
        5+(actualState (W 6) (q 6) j).high)
    (htail : TailPorts W q j)
    (hbinary : ∀ i, i < W 10 → q 10 i = 0 ∨ q 10 i = 11) :
    ∃ k, j ≤ k ∧ k < W 6 ∧ q 7 k = 14 ∧
      (∀ i, j ≤ i → i < k → q 7 i = 9) ∧
      (k-j)%2 = 0 ∧ TailPorts W q k ∧
      (actualState (W 6) (q 6) k).delay.toNat+
        (actualState (W 6) (q 6) k).low =
          5+(actualState (W 6) (q 6) k).high ∧
      q 6 k = 9+9*(actualState (W 6) (q 6) k).high ∧
      (actualState (W 6) (q 6) (k+1)).low =
        (actualState (W 6) (q 6) k).high ∧
      (actualState (W 6) (q 6) (k+1)).delay.toNat+
        (actualState (W 6) (q 6) (k+1)).low =
          9+(actualState (W 6) (q 6) (k+1)).high ∧
      OneOneTail (fun r => actualState (W (r+7)) (q (r+7)) (k+1)) := by
  have carry_zero : DecimalDigits.carry (q 7) (W 7) = 0 := htail.1.1
  obtain ⟨k,hjk,hlast,_hkl,_hkh,hneq,hOriginalPrefix⟩ :=
    actual_first_zero_one_full_exit (q 7) (W 7) j (ha 7 (by decide))
      carry_zero htail.1.2.1 htail.1.2.2
  have hk : k < W 6 := by omega
  have emitted_prefix : ∀ i, j ≤ i → i < k →
      nextColumns (q 6) (W 6) i = 9 := by
    intro i lower upper
    exact (hcols 6 (by decide) i (by
      change i < W 7
      omega)).symm.trans (hOriginalPrefix i lower upper)
  have balances := actual_nine_prefix_balance_five_parity (q 6) (W 6) j k
    (ha 6 (by decide)) hjk (Nat.le_of_lt hk) hg hbalance emitted_prefix
  have finish := selected_zero_one_exit_fourteen_even_reset W q j k
    ha hcols hwidth hmin hg htail hbinary hjk hk hneq hOriginalPrefix balances
  exact ⟨k,hjk,hk,finish⟩

#print axioms growing_fourteen_balance_five
#print axioms actual_first_zero_one_fourteen_even_reset
#print axioms selected_zero_one_exit_fourteen_even_reset
#print axioms actual_first_zero_one_full_fourteen_even_reset
/-- A balance-four growing H followed by the SAME G01/F110/E00 tail
either emits G9 or enters the original H/G high trap on this column. -/
theorem balance_four_zero_one_trap_or_nine :
    ∀ (s t : Nat → State) (a : Nat → Nat)
    (_ht : ∀ r, r < 4 → Transition (s r) (a r) (t r))
    (_he : ∀ r, r < 4 → emit (s r) (a r) (t r).high = a (r+1))
    (_hg : (s 0).overflow = 1)
    (_hl : (s 0).low ≤ 1)
    (_hbal : (s 0).delay.toNat+(s 0).low = 4+(s 0).high)
    (_hp : ZeroOneTail (fun r => s (r+1)))
    (_hb : a 4 = 0 ∨ a 4 = 11),
    HighTrapped (t 0) (t 1) ∨ a 1 = 9 := by
  intro s t a ht he hg hl hbal hp hb
  have hh : (s 0).high ≤ 1 := by
    have cap := (ht 0 (by decide)).1
    have bit := (ht 0 (by decide)).2.2.1
    have quot := (ht 0 (by decide)).2.2.2.1
    omega
  have hem : (a 0+(s 0).low)%10+(s 0).delay.toNat = a 1 := by
    simpa only [emit,hg,Nat.one_ne_zero,if_false] using he 0 (by decide)
  have gcap : a 1 ≤ 14 := by
    have rem := Nat.mod_lt (a 0+(s 0).low) (by decide : 0 < 10)
    omega
  have tailCases :
      (a 1 = 9 ∧ a 2 = 9 ∧ a 3 = 0 ∧ a 4 = 0) ∨
      (a 1 = 14 ∧ a 2 = 9 ∧ a 3 = 0 ∧ a 4 = 0) ∨
      (a 1 = 17 ∧ a 2 = 14 ∧ a 3 = 5 ∧ a 4 = 11) :=
    zero_one_binary_tail_cases
      (fun r => s (r+1)) (fun r => t (r+1)) (fun r => a (r+1))
      (by intro r hr; exact ht (r+1) (by omega))
      (by intro r hr; exact he (r+1) (by omega)) hp hb
  rcases tailCases with hn | h14 | h17
  · exact Or.inr hn.1
  · apply Or.inl
    exact balance_four_fourteen_high_trap (s 0) (t 0) (s 1) (t 1) (a 0)
      (ht 0 (by decide)) ((he 0 (by decide)).trans h14.1)
      hg hl hbal
      (by simpa only [h14.1] using ht 1 (by decide))
      (by simpa only [h14.1,h14.2.1] using he 1 (by decide))
      hp.1.1 hp.1.2.1
  · have g17 : a 1 = 17 := h17.1
    omega

#print axioms Direct196Overflow.AZeroZeroOneNineRun.balance_four_zero_one_trap_or_nine

end Direct196Overflow.AZeroZeroOneNineRun
