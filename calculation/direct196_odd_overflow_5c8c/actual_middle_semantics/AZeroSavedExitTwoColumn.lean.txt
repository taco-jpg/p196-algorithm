import P196.Direct196Overflow.AZeroBinaryTailForcing
import P196.Direct196Overflow.AZeroLowCarryPropagation

/-!
The retained m6 exit tail has no two consecutive original columns.
The R overflow flag is retained; its other ports are unrestricted.
Both saved P112 and P013 representations are included.
Only the first D coefficient is required to be binary. The shared middle
states are literal, and no centre or ordinary-orbit claim is made here.
-/
namespace Direct196Overflow.AZeroSavedExitTwoColumn
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroBinaryTailForcing
open Direct196Overflow.AZeroLowCarryPropagation
set_option autoImplicit false
set_option Elab.async false

def Port (s : State) (g l h d : Nat) : Prop :=
  s.overflow = g ∧ s.low = l ∧ s.high = h ∧ s.delay.toNat = d

/-- The original eight-row L..E tail, independent of R and P ports. -/
def TailFamily (s : Nat → State) : Prop :=
  Port (s 2) 0 1 0 0 ∧ Port (s 3) 0 0 1 0 ∧
  Port (s 4) 0 1 0 0 ∧ Port (s 5) 0 1 0 0 ∧
  Port (s 6) 1 0 0 9 ∧ Port (s 7) 0 1 1 0 ∧
  Port (s 8) 1 1 1 0 ∧ Port (s 9) 0 0 0 0

private def TailZero (a : Nat → Nat) (t : Nat → State) : Prop :=
  a 4 = 0 ∧ a 5 = 2 ∧ a 6 = 5 ∧ a 7 = 14 ∧
  a 8 = 9 ∧ a 9 = 0 ∧ a 10 = 0 ∧
  (t 3).high = 0 ∧ (t 4).high = 1 ∧ (t 5).high = 0 ∧
  (t 7).high = 0 ∧ (t 8).high = 1 ∧ (t 9).high = 0

private def TailEleven (a : Nat → Nat) (t : Nat → State) : Prop :=
  a 4 = 1 ∧ a 5 = 3 ∧ a 6 = 7 ∧ a 7 = 16 ∧
  a 8 = 14 ∧ a 9 = 5 ∧ a 10 = 11 ∧
  (t 3).high = 1 ∧ (t 4).high = 0 ∧ (t 5).high = 0 ∧
  (t 7).high = 1 ∧ (t 9).high = 1

/-- Saved R,P,L,K,J,I,H,G,F,E family with the same exact L..E tail.
R retains its growth flag. P112 and P013 have the same forced successor.
No-growth delay records the original sentinel's toNat value. -/
def ExitFamily (s : Nat → State) : Prop :=
  (s 0).overflow = 1 ∧
  (Port (s 1) 1 1 1 2 ∨ Port (s 1) 1 0 1 3) ∧
  TailFamily s

/-- All meaningful next ports in the first-output-zero arm. -/
def ZeroAfter (t : Nat → State) : Prop :=
  (t 1).high ≤ 1 ∧ Port (t 1) 1 1 (t 1).high (1+(t 1).high) ∧
  Port (t 2) 0 0 1 0 ∧ Port (t 3) 0 1 0 0 ∧
  Port (t 4) 0 0 1 0 ∧ Port (t 5) 0 0 0 0 ∧
  (t 6).high ≤ 1 ∧ Port (t 6) 1 0 (t 6).high (5+(t 6).high) ∧
  Port (t 7) 0 1 0 0 ∧ Port (t 8) 1 1 1 0 ∧ Port (t 9) 0 0 0 0

/-- All meaningful next ports in the first-output-eleven arm. -/
def ElevenAfter (t : Nat → State) : Prop :=
  (t 1).high ≤ 1 ∧ Port (t 1) 1 1 (t 1).high (1+(t 1).high) ∧
  Port (t 2) 0 0 1 0 ∧ Port (t 3) 0 1 1 0 ∧
  Port (t 4) 0 0 0 0 ∧ Port (t 5) 0 0 0 0 ∧
  (t 6).high ≤ 1 ∧ Port (t 6) 1 0 (t 6).high (7+(t 6).high) ∧
  Port (t 7) 0 1 1 0 ∧
  (t 8).high ≤ 1 ∧ Port (t 8) 1 1 (t 8).high (4+(t 8).high) ∧
  Port (t 9) 0 0 1 0

private theorem next_port
    (s t : State) (x g l h d : Nat)
    (ht : Transition s x t) (hp : Port s g l h d) :
    Port t g ((x+l)/10) t.high
      (if g = 0 then 0 else (x+t.high)%10) := by
  have hg := congrArg State.overflow ht.2.2.2.2
  have hl := congrArg State.low ht.2.2.2.2
  have hd := congrArg (fun z : State => z.delay.toNat) ht.2.2.2.2
  refine ⟨?_,?_,rfl,?_⟩
  · simpa only [nextState,hp.1] using hg
  · simpa only [nextState,hp.2.1] using hl
  · by_cases hzero : g = 0
    · simpa [nextState,hp.1,hzero] using hd
    · simpa [nextState,hp.1,hzero] using hd

private theorem low_one_small_input
    (x b y : Nat) (_hb : b ≤ 1)
    (_hq : (x+b)/10 = 0)
    (_he : (x+1)%10+(x+b)%10 = y) (_hy : y ≤ 8) :
    2*x+1+b = y := by
  have hm := Nat.mod_add_div (x+1) 10
  have hn := Nat.mod_add_div (x+b) 10
  omega

private theorem high_one_tiny_output
    (x b : Nat) (_hx : x ≤ 18) (_hb : b ≤ 1)
    (_hq : (x+b)/10 = 1)
    (_he : x%10+(x+b)%10 ≤ 1) : x = 10 := by
  have hm := Nat.mod_add_div x 10
  have hn := Nat.mod_add_div (x+b) 10
  omega

private theorem low_one_output_ten
    (x b : Nat) (_hb : b ≤ 1)
    (_hq : (x+b)/10 = 0)
    (_he : (x+1)%10+(x+b)%10 = 10) :
    x = 4 ∧ b = 1 := by
  have hm := Nat.mod_add_div (x+1) 10
  have hn := Nat.mod_add_div (x+b) 10
  omega

private theorem growing_one_one_output_four
    (x b : Nat) (_hx : x ≤ 18) (_hb : b ≤ 1)
    (_hq : (x+b)/10 = 1)
    (_he : (x+1)%10+2 = 4) : x = 11 := by
  have hm := Nat.mod_add_div (x+1) 10
  omega

private theorem growing_zero_one_output_four
    (x b : Nat) (_hx : x ≤ 18) (_hb : b ≤ 1)
    (_hq : (x+b)/10 = 1)
    (_he : x%10+3 = 4) : x = 11 := by
  omega

private theorem first_P_successor
    (s t : State) (x : Nat) (ht : Transition s x t)
    (hp : Port s 1 1 1 2 ∨ Port s 1 0 1 3)
    (he : emit s x t.high = 4) :
    x = 11 ∧ Port t 1 1 t.high (1+t.high) := by
  have hb := ht.2.2.1
  rcases hp with p | p
  · have hq : (x+t.high)/10 = 1 := ht.2.2.2.1.trans p.2.2.1
    have hem : (x+1)%10+2 = 4 := by
      simpa only [emit,p.1,Nat.one_ne_zero,if_false,p.2.1,p.2.2.2] using he
    have hx := growing_one_one_output_four x t.high ht.1 hb hq hem
    have hm : (11+t.high)%10 = 1+t.high := by omega
    refine ⟨hx,?_⟩
    simpa [hx,hm] using next_port s t x 1 1 1 2 ht p
  · have hq : (x+t.high)/10 = 1 := ht.2.2.2.1.trans p.2.2.1
    have hem : x%10+3 = 4 := by
      simpa only [emit,p.1,Nat.one_ne_zero,if_false,p.2.1,p.2.2.2,
        Nat.add_zero] using he
    have hx := growing_zero_one_output_four x t.high ht.1 hb hq hem
    have hm : (11+t.high)%10 = 1+t.high := by omega
    refine ⟨hx,?_⟩
    simpa [hx,hm] using next_port s t x 1 0 1 3 ht p

private theorem fourteen_tail
    (bg bf be x y z : Nat)
    (_hbg : bg ≤ 1) (_hbf : bf ≤ 1) (_hbe : be ≤ 1)
    (_hx : x = 9+bg) (_hy : y = (x+1)%10)
    (_hq : (x+bf)/10 = 1)
    (_hz : z = y%10+(y+be)%10) (_hb : z = 0 ∨ z = 11) :
    x = 9 ∧ y = 0 ∧ z = 0 ∧ bg = 0 ∧ bf = 1 ∧ be = 0 := by
  omega

private theorem sixteen_tail
    (bg be x y z : Nat)
    (_hbg : bg ≤ 1) (_hbe : be ≤ 1)
    (_hx : x = 13+bg) (_hy : y = (x+1)%10)
    (_hz : z = y%10+(y+be)%10) (_hb : z = 0 ∨ z = 11) :
    x = 14 ∧ y = 5 ∧ z = 11 ∧ bg = 1 ∧ be = 1 := by
  omega

private theorem tail_forcing
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (hp : TailFamily s) (hb : a 10 = 0 ∨ a 10 = 11) :
    a 2 = 4 ∧ a 3 = 10 ∧ (t 2).high = 1 ∧
      (TailZero a t ∨ TailEleven a t) := by
  have l := hp.1
  have k := hp.2.1
  have j := hp.2.2.1
  have i := hp.2.2.2.1
  have h := hp.2.2.2.2.1
  have g := hp.2.2.2.2.2.1
  have f := hp.2.2.2.2.2.2.1
  have e := hp.2.2.2.2.2.2.2
  have ha7 : a 7 = 14 ∨ a 7 = 16 :=
    terminal_three_inputs_public (s 7) (s 8) (s 9) (t 7) (t 8) (t 9)
      (a 7) (a 8) (a 9) (a 10)
      (ht 7 (by decide) (by decide)) (ht 8 (by decide) (by decide))
      (ht 9 (by decide) (by decide))
      (he 7 (by decide) (by decide)) (he 8 (by decide) (by decide))
      (he 9 (by decide) (by decide))
      ⟨g.1,g.2.1,g.2.2.1⟩ f ⟨e.1,e.2.1,e.2.2.1⟩ hb
  have hq6 : (a 6+(t 6).high)/10 = 0 :=
    (ht 6 (by decide) (by decide)).2.2.2.1.trans h.2.2.1
  have hm6 : a 6 % 10 = a 6 := Nat.mod_eq_of_lt (by omega)
  have he6 : a 6+9 = a 7 := by
    simpa only [emit,h.1,Nat.one_ne_zero,if_false,h.2.1,h.2.2.2,
      Nat.add_zero,hm6] using he 6 (by decide) (by decide)
  have ha6 : a 6 = 5 ∨ a 6 = 7 := by omega
  have hb5 := (ht 5 (by decide) (by decide)).2.2.1
  have hq5 : (a 5+(t 5).high)/10 = 0 :=
    (ht 5 (by decide) (by decide)).2.2.2.1.trans i.2.2.1
  have he5 : (a 5+1)%10+(a 5+(t 5).high)%10 = a 6 := by
    simpa only [emit,i.1,if_true,i.2.1] using he 5 (by decide) (by decide)
  have lin5 := low_one_small_input (a 5) (t 5).high (a 6)
    hb5 hq5 he5 (by omega)
  have ha5 : a 5 = 2 ∨ a 5 = 3 := by omega
  have hb4 := (ht 4 (by decide) (by decide)).2.2.1
  have hq4 : (a 4+(t 4).high)/10 = 0 :=
    (ht 4 (by decide) (by decide)).2.2.2.1.trans j.2.2.1
  have he4 : (a 4+1)%10+(a 4+(t 4).high)%10 = a 5 := by
    simpa only [emit,j.1,if_true,j.2.1] using he 4 (by decide) (by decide)
  have lin4 := low_one_small_input (a 4) (t 4).high (a 5)
    hb4 hq4 he4 (by omega)
  have ha4 : a 4 ≤ 1 := by omega
  have hb3 := (ht 3 (by decide) (by decide)).2.2.1
  have hq3 : (a 3+(t 3).high)/10 = 1 :=
    (ht 3 (by decide) (by decide)).2.2.2.1.trans k.2.2.1
  have he3 : a 3%10+(a 3+(t 3).high)%10 = a 4 := by
    simpa only [emit,k.1,if_true,k.2.1,Nat.add_zero]
      using he 3 (by decide) (by decide)
  have ha3 := high_one_tiny_output (a 3) (t 3).high
    (ht 3 (by decide) (by decide)).1 hb3 hq3 (by omega)
  have mid3 : (t 3).high = a 4 := by
    rw [ha3] at he3
    omega
  have hq2 : (a 2+(t 2).high)/10 = 0 :=
    (ht 2 (by decide) (by decide)).2.2.2.1.trans l.2.2.1
  have he2 : (a 2+1)%10+(a 2+(t 2).high)%10 = 10 := by
    simpa only [emit,l.1,if_true,l.2.1,ha3]
      using he 2 (by decide) (by decide)
  obtain ⟨ha2,hh2⟩ := low_one_output_ten (a 2) (t 2).high
    (ht 2 (by decide) (by decide)).2.2.1 hq2 he2
  have hb7 := (ht 7 (by decide) (by decide)).2.2.1
  have hb8 := (ht 8 (by decide) (by decide)).2.2.1
  have hb9 := (ht 9 (by decide) (by decide)).2.2.1
  have he8 : a 9 = (a 8+1)%10 := by
    simpa only [emit,f.1,Nat.one_ne_zero,if_false,f.2.1,f.2.2.2,
      Nat.add_zero] using (he 8 (by decide) (by decide)).symm
  have he9 : a 10 = a 9%10+(a 9+(t 9).high)%10 := by
    simpa only [emit,e.1,if_true,e.2.1,Nat.add_zero]
      using (he 9 (by decide) (by decide)).symm
  rcases ha7 with h7 | h7
  · have hm7 : (14+(t 7).high)%10 = 4+(t 7).high := by omega
    have he7 : a 8 = 9+(t 7).high := by
      have hx := (he 7 (by decide) (by decide)).symm
      simp only [emit,g.1,if_true,g.2.1,h7,Nat.reduceAdd,Nat.reduceMod,hm7] at hx
      omega
    have hq8 : (a 8+(t 8).high)/10 = 1 :=
      (ht 8 (by decide) (by decide)).2.2.2.1.trans f.2.2.1
    obtain ⟨ha8,ha9,ha10,hh7,hh8,hh9⟩ :=
      fourteen_tail (t 7).high (t 8).high (t 9).high (a 8) (a 9) (a 10)
        hb7 hb8 hb9 he7 he8 hq8 he9 hb
    have h6 : a 6 = 5 := by omega
    have h5 : a 5 = 2 := by omega
    have hh5 : (t 5).high = 0 := by omega
    have h4 : a 4 = 0 := by omega
    have hh4 : (t 4).high = 1 := by omega
    have hh3 : (t 3).high = 0 := by omega
    exact ⟨ha2,ha3,hh2,Or.inl ⟨h4,h5,h6,h7,ha8,ha9,ha10,hh3,hh4,hh5,hh7,hh8,hh9⟩⟩
  · have hm7 : (16+(t 7).high)%10 = 6+(t 7).high := by omega
    have he7 : a 8 = 13+(t 7).high := by
      have hx := (he 7 (by decide) (by decide)).symm
      simp only [emit,g.1,if_true,g.2.1,h7,Nat.reduceAdd,Nat.reduceMod,hm7] at hx
      omega
    obtain ⟨ha8,ha9,ha10,hh7,hh9⟩ :=
      sixteen_tail (t 7).high (t 9).high (a 8) (a 9) (a 10)
        hb7 hb9 he7 he8 he9 hb
    have h6 : a 6 = 7 := by omega
    have h5 : a 5 = 3 := by omega
    have hh5 : (t 5).high = 0 := by omega
    have h4 : a 4 = 1 := by omega
    have hh4 : (t 4).high = 0 := by omega
    have hh3 : (t 3).high = 1 := by omega
    exact ⟨ha2,ha3,hh2,Or.inr ⟨h4,h5,h6,h7,ha8,ha9,ha10,hh3,hh4,hh5,hh7,hh9⟩⟩

/-- The exact exit has only these two correlated original next-port tuples.
The first binary output remains correlated with its entire successor. -/
theorem exit_next_port_cases
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (hp : ExitFamily s) (hb : a 10 = 0 ∨ a 10 = 11) :
    (a 10 = 0 ∧ ZeroAfter t) ∨ (a 10 = 11 ∧ ElevenAfter t) := by
  have p := hp.2.1
  have l := hp.2.2.1
  have k := hp.2.2.2.1
  have j := hp.2.2.2.2.1
  have i := hp.2.2.2.2.2.1
  have h := hp.2.2.2.2.2.2.1
  have g := hp.2.2.2.2.2.2.2.1
  have f := hp.2.2.2.2.2.2.2.2.1
  have e := hp.2.2.2.2.2.2.2.2.2
  obtain ⟨ha2,ha3,hh2,hcases⟩ := tail_forcing s t a ht he hp.2.2 hb
  have hb1 := (ht 1 (by decide) (by decide)).2.2.1
  obtain ⟨_ha1,np⟩ := first_P_successor (s 1) (t 1) (a 1)
    (ht 1 (by decide) (by decide)) p
    (by simpa only [ha2] using he 1 (by decide) (by decide))
  have hb6 := (ht 6 (by decide) (by decide)).2.2.1
  have hb8 := (ht 8 (by decide) (by decide)).2.2.1
  have nl : Port (t 2) 0 0 1 0 := by
    simpa [ha2,hh2] using next_port (s 2) (t 2) (a 2) 0 1 0 0
      (ht 2 (by decide) (by decide)) l
  rcases hcases with hz | ho
  · rcases hz with ⟨h4,h5,h6,h7,ha8,ha9,ha10,hh3,hh4,hh5,hh7,hh8,hh9⟩
    have hmH : (5+(t 6).high)%10 = 5+(t 6).high :=
      Nat.mod_eq_of_lt (by omega)
    refine Or.inl ⟨ha10,hb1,np,nl,?_,?_,?_,hb6,?_,?_,?_,?_⟩
    · simpa [ha3,hh3] using next_port (s 3) (t 3) (a 3) 0 0 1 0
        (ht 3 (by decide) (by decide)) k
    · simpa [h4,hh4] using next_port (s 4) (t 4) (a 4) 0 1 0 0
        (ht 4 (by decide) (by decide)) j
    · simpa [h5,hh5] using next_port (s 5) (t 5) (a 5) 0 1 0 0
        (ht 5 (by decide) (by decide)) i
    · simpa [h6,hmH] using next_port (s 6) (t 6) (a 6) 1 0 0 9
        (ht 6 (by decide) (by decide)) h
    · simpa [h7,hh7] using next_port (s 7) (t 7) (a 7) 0 1 1 0
        (ht 7 (by decide) (by decide)) g
    · simpa [ha8,hh8] using next_port (s 8) (t 8) (a 8) 1 1 1 0
        (ht 8 (by decide) (by decide)) f
    · simpa [ha9,hh9] using next_port (s 9) (t 9) (a 9) 0 0 0 0
        (ht 9 (by decide) (by decide)) e
  · rcases ho with ⟨h4,h5,h6,h7,ha8,ha9,ha10,hh3,hh4,hh5,hh7,hh9⟩
    have hmH : (7+(t 6).high)%10 = 7+(t 6).high :=
      Nat.mod_eq_of_lt (by omega)
    have hmF : (14+(t 8).high)%10 = 4+(t 8).high := by omega
    refine Or.inr ⟨ha10,hb1,np,nl,?_,?_,?_,hb6,?_,?_,hb8,?_,?_⟩
    · simpa [ha3,hh3] using next_port (s 3) (t 3) (a 3) 0 0 1 0
        (ht 3 (by decide) (by decide)) k
    · simpa [h4,hh4] using next_port (s 4) (t 4) (a 4) 0 1 0 0
        (ht 4 (by decide) (by decide)) j
    · simpa [h5,hh5] using next_port (s 5) (t 5) (a 5) 0 1 0 0
        (ht 5 (by decide) (by decide)) i
    · simpa [h6,hmH] using next_port (s 6) (t 6) (a 6) 1 0 0 9
        (ht 6 (by decide) (by decide)) h
    · simpa [h7,hh7] using next_port (s 7) (t 7) (a 7) 0 1 1 0
        (ht 7 (by decide) (by decide)) g
    · simpa [ha8,hmF] using next_port (s 8) (t 8) (a 8) 1 1 1 0
        (ht 8 (by decide) (by decide)) f
    · simpa [ha9,hh9] using next_port (s 9) (t 9) (a 9) 0 0 0 0
        (ht 9 (by decide) (by decide)) e

private theorem zero_after_prefix_scalar
    (b c d bl bk bj : Nat)
    (_hb : b ≤ 11) (_hbl : bl ≤ 1) (_hbk : bk ≤ 1) (_hbj : bj ≤ 1)
    (_hql : (b+bl)/10 = 1) (_hel : c = b%10+(b+bl)%10)
    (_hqk : (c+bk)/10 = 0) (_hek : d = (c+1)%10+(c+bk)%10)
    (_hqj : (d+bj)/10 = 1) : b = 9 ∧ c = 9 ∧ bl = 1 := by
  have hb9 : 9 ≤ b := by omega
  by_cases h9 : b = 9
  · have hbl : bl = 1 := by omega
    refine ⟨h9,?_,hbl⟩
    simpa only [h9,hbl,Nat.reduceAdd,Nat.reduceMod] using _hel
  · have hb10 : 10 ≤ b := by omega
    have hdivb : b/10 = 1 := by omega
    have hm0 := Nat.mod_add_div b 10
    have hm1 := Nat.mod_add_div (b+bl) 10
    rw [hdivb] at hm0
    rw [_hql] at hm1
    have hc : c ≤ 3 := by omega
    have hc1 : (c+1)%10 = c+1 := Nat.mod_eq_of_lt (by omega)
    have hck : (c+bk)%10 = c+bk := Nat.mod_eq_of_lt (by omega)
    rw [hc1,hck] at _hek
    omega

private theorem no_zero_after_column
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, 1 ≤ r → r < 9 →
      emit (s r) (a r) (t r).high = a (r+1))
    (hp : ZeroAfter s) : False := by
  rcases hp with ⟨hbP,p,l,k,j,i,_hbH,h,g,_f,_e⟩
  have he1 : a 2 = (a 1+(s 1).low)%10 + (1+(s 1).high) := by
    simpa only [emit,p.1,Nat.one_ne_zero,if_false,p.2.2.2]
      using (he 1 (by decide) (by decide)).symm
  have hr1 := Nat.mod_lt (a 1+(s 1).low) (by decide : 0 < 10)
  have hb2 : a 2 ≤ 11 := by omega
  have hbL := (ht 2 (by decide) (by decide)).2.2.1
  have hbK := (ht 3 (by decide) (by decide)).2.2.1
  have hbJ := (ht 4 (by decide) (by decide)).2.2.1
  have hqL : (a 2+(t 2).high)/10 = 1 :=
    (ht 2 (by decide) (by decide)).2.2.2.1.trans l.2.2.1
  have heL : a 3 = a 2%10+(a 2+(t 2).high)%10 := by
    simpa only [emit,l.1,if_true,l.2.1,Nat.add_zero]
      using (he 2 (by decide) (by decide)).symm
  have hqK : (a 3+(t 3).high)/10 = 0 :=
    (ht 3 (by decide) (by decide)).2.2.2.1.trans k.2.2.1
  have heK : a 4 = (a 3+1)%10+(a 3+(t 3).high)%10 := by
    simpa only [emit,k.1,if_true,k.2.1]
      using (he 3 (by decide) (by decide)).symm
  have hqJ : (a 4+(t 4).high)/10 = 1 :=
    (ht 4 (by decide) (by decide)).2.2.2.1.trans j.2.2.1
  obtain ⟨_ha2,ha3,_hhL⟩ := zero_after_prefix_scalar
    (a 2) (a 3) (a 4) (t 2).high (t 3).high (t 4).high
    hb2 hbL hbK hbJ hqL heL hqK heK hqJ
  have hhK : (t 3).high = 0 := by omega
  have ha4 : a 4 = 9 := by
    simpa only [ha3,hhK,Nat.reduceAdd,Nat.reduceMod] using heK
  have hhJ : (t 4).high = 1 := by omega
  have ha5 : a 5 = 9 := by
    simpa only [emit,j.1,if_true,j.2.1,ha4,hhJ,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceMod] using (he 4 (by decide) (by decide)).symm
  have hqI : (a 5+(t 5).high)/10 = 0 :=
    (ht 5 (by decide) (by decide)).2.2.2.1.trans i.2.2.1
  have hhI : (t 5).high = 0 := by omega
  have ha6 : a 6 = 18 := by
    simpa only [emit,i.1,if_true,i.2.1,ha5,hhI,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceMod] using (he 5 (by decide) (by decide)).symm
  have hbH := (ht 6 (by decide) (by decide)).2.2.1
  have hqH : (a 6+(t 6).high)/10 = (s 6).high :=
    (ht 6 (by decide) (by decide)).2.2.2.1
  have hhH : (s 6).high = 1 := by omega
  have ha7 : a 7 = 14 := by
    simpa only [emit,h.1,Nat.one_ne_zero,if_false,h.2.1,h.2.2.2,
      hhH,ha6,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod]
      using (he 6 (by decide) (by decide)).symm
  have hqG : (a 7+(t 7).high)/10 = 0 :=
    (ht 7 (by decide) (by decide)).2.2.2.1.trans g.2.2.1
  omega

private theorem no_eleven_after_column
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, 1 ≤ r → r < 9 →
      emit (s r) (a r) (t r).high = a (r+1))
    (hp : ElevenAfter s) : False := by
  rcases hp with ⟨hbP,p,l,k,j,i,_hbH,h,g,_hbF,f,e⟩
  have hpd : (s 1).delay.toNat ≤ 4 := by
    have hd := p.2.2.2
    omega
  obtain ⟨_ha2,ha3,_hhL⟩ := small_delay_forces_nines
    (s 1) (s 2) (s 3) (t 1) (t 2) (t 3) (a 1) (a 2) (a 3)
    (ht 1 (by decide) (by decide)) (ht 2 (by decide) (by decide))
    (ht 3 (by decide) (by decide))
    (he 1 (by decide) (by decide)) (he 2 (by decide) (by decide))
    p.1 hpd l.1 l.2.1 l.2.2.1 k.2.2.1
  have hbK := (ht 3 (by decide) (by decide)).2.2.1
  have hqK : (a 3+(t 3).high)/10 = 1 :=
    (ht 3 (by decide) (by decide)).2.2.2.1.trans k.2.2.1
  have hhK : (t 3).high = 1 := by omega
  have ha4 : a 4 = 0 := by
    simpa only [emit,k.1,if_true,k.2.1,ha3,hhK,
      Nat.reduceAdd,Nat.reduceMod] using (he 3 (by decide) (by decide)).symm
  have hbJ := (ht 4 (by decide) (by decide)).2.2.1
  have hmJ : (t 4).high % 10 = (t 4).high := Nat.mod_eq_of_lt (by omega)
  have ha5 : a 5 = (t 4).high := by
    simpa only [emit,j.1,if_true,j.2.1,ha4,Nat.add_zero,Nat.zero_add,
      Nat.reduceMod,hmJ] using (he 4 (by decide) (by decide)).symm
  have h5 : a 5 ≤ 1 := by omega
  have hbI := (ht 5 (by decide) (by decide)).2.2.1
  have hmI : a 5%10 = a 5 := Nat.mod_eq_of_lt (by omega)
  have hmIb : (a 5+(t 5).high)%10 = a 5+(t 5).high :=
    Nat.mod_eq_of_lt (by omega)
  have he5 : a 6 = a 5+(a 5+(t 5).high) := by
    simpa only [emit,i.1,if_true,i.2.1,Nat.add_zero,hmI,hmIb]
      using (he 5 (by decide) (by decide)).symm
  have h6 : a 6 ≤ 3 := by omega
  have hbH := (ht 6 (by decide) (by decide)).2.2.1
  have hqH : (a 6+(t 6).high)/10 = (s 6).high :=
    (ht 6 (by decide) (by decide)).2.2.2.1
  have hhH : (s 6).high = 0 := by omega
  have hmH : a 6%10 = a 6 := Nat.mod_eq_of_lt (by omega)
  have he6 : a 7 = a 6+7 := by
    simpa only [emit,h.1,Nat.one_ne_zero,if_false,h.2.1,h.2.2.2,
      hhH,Nat.add_zero,hmH] using (he 6 (by decide) (by decide)).symm
  have hbG := (ht 7 (by decide) (by decide)).2.2.1
  have hqG : (a 7+(t 7).high)/10 = 1 :=
    (ht 7 (by decide) (by decide)).2.2.2.1.trans g.2.2.1
  have h7 : a 7 = 9 ∨ a 7 = 10 := by omega
  have he7 : a 8 = (a 7+1)%10+(a 7+(t 7).high)%10 := by
    simpa only [emit,g.1,if_true,g.2.1]
      using (he 7 (by decide) (by decide)).symm
  have h8 : a 8 ≤ 2 := by omega
  have hbF := (ht 8 (by decide) (by decide)).2.2.1
  have hqF : (a 8+(t 8).high)/10 = (s 8).high :=
    (ht 8 (by decide) (by decide)).2.2.2.1
  have hhF : (s 8).high = 0 := by omega
  have hmF : (a 8+1)%10 = a 8+1 := Nat.mod_eq_of_lt (by omega)
  have he8 : a 9 = a 8+1+4 := by
    simpa only [emit,f.1,Nat.one_ne_zero,if_false,f.2.1,f.2.2.2,
      hhF,Nat.add_zero,hmF] using (he 8 (by decide) (by decide)).symm
  have hqE : (a 9+(t 9).high)/10 = 1 :=
    (ht 9 (by decide) (by decide)).2.2.2.1.trans e.2.2.1
  have hbE := (ht 9 (by decide) (by decide)).2.2.1
  omega

/-- Two consecutive original columns from the retained exit are impossible.
The first output D is binary; the second D has no restriction and is unused.
Every second-column transition starts at the same first-column successor. -/
theorem exit_two_columns_impossible
    (s t u : Nat → State) (a b : Nat → Nat)
    (ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (ht' : ∀ r, 1 ≤ r → r < 10 → Transition (t r) (b r) (u r))
    (he' : ∀ r, 1 ≤ r → r < 9 →
      emit (t r) (b r) (u r).high = b (r+1))
    (hp : ExitFamily s) (hb : a 10 = 0 ∨ a 10 = 11) : False := by
  rcases exit_next_port_cases s t a ht he hp hb with ⟨_,hz⟩ | ⟨_,ho⟩
  · exact no_zero_after_column t u b ht' he' hz
  · exact no_eleven_after_column t u b ht' he' ho

/-- The separate P101 branch is already impossible in one original column.
The same binary L..E suffix forces L4, hence P2. A growing R with delay
at least7 cannot emit that same P input. -/
theorem root_delay_one_column_impossible
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 10 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (hr : (s 0).overflow = 1)
    (hd : 7 ≤ (s 0).delay.toNat)
    (hp : Port (s 1) 1 1 0 1)
    (hTail : TailFamily s)
    (hb : a 10 = 0 ∨ a 10 = 11) : False := by
  have ha2 := (tail_forcing s t a
    (by intro r _hr hr10; exact ht r hr10)
    (by intro r _hr hr10; exact he r hr10) hTail hb).1
  have hq1 : (a 1+(t 1).high)/10 = 0 :=
    (ht 1 (by decide)).2.2.2.1.trans hp.2.2.1
  have he1 : (a 1+1)%10+1 = 4 := by
    simpa only [emit,hp.1,Nat.one_ne_zero,if_false,hp.2.1,hp.2.2.2,ha2]
      using he 1 (by decide)
  have ha1 : a 1 = 2 := by
    have hm := Nat.mod_add_div (a 1+1) 10
    omega
  have he0 : a 1 = (a 0+(s 0).low)%10+(s 0).delay.toNat := by
    simpa only [emit,hr,Nat.one_ne_zero,if_false]
      using (he 0 (by decide)).symm
  omega

#print axioms exit_next_port_cases
#print axioms exit_two_columns_impossible
#print axioms root_delay_one_column_impossible
end Direct196Overflow.AZeroSavedExitTwoColumn
