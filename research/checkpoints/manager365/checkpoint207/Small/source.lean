import P196.Direct196Nongrowth.KFourPositiveExitResetCore

/-!
SOURCE_ONLY_UNCOMPILED.
The remaining small emitted exits on the same three nongrowing rows.
The4/9 entries force a genuine nine interval ending at a retained later
high coefficient. The growing predecessor is transported through that
interval; no extra row, clock, room, or selector is introduced.
-/
namespace Direct196Nongrowth.KFourPositiveSmallExitCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourPositiveSecondCore
open Direct196Nongrowth.KFourPositiveExitResetCore

set_option autoImplicit false
set_option Elab.async false

private theorem quotient_bounds (a b : Nat) (h : b=a/10) :
    10*b≤a ∧ a≤10*b+9 := by
  have hm := Nat.mod_lt a (by decide : 0<10)
  have he := Nat.mod_add_div a 10
  rw [← h] at he
  omega

private structure Cell (x y l b ln bn : Nat) : Prop where
  bound : x≤18
  low_bit : l≤1
  back_bit : b≤1
  next_low_bit : ln≤1
  next_back_bit : bn≤1
  low : ln=(x+l)/10
  back : b=(x+bn)/10
  balance : y+10*(ln+b)=2*x+l+bn

private theorem cell_at (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i<L) (hng : carry q L=0) :
    Cell (q i) (nextColumns q L i) (carry q i) (backCarry q L i)
      (carry q (i+1)) (backCarry q L (i+1)) := by
  have ht := folded_carry_transition q L i hi ha.2.2.2.1
  have he := next_column_no_overflow q L i hi ha.2.2.2.1 hng
  have idx : L-(i+1)=L-1-i := by omega
  refine ⟨ha.2.2.1 i hi, carry_bounded q L ha.2.2.1 i (by omega),
    backCarry_bounded q L i ha.2.2.1,
    carry_bounded q L ha.2.2.1 (i+1) (by omega),
    backCarry_bounded q L (i+1) ha.2.2.1, ht.1, ?_, ?_⟩
  · simpa only [backCarry, idx] using ht.2
  · simpa only [backCarry, idx] using he

private theorem admissible_rows (q : Nat → Nat) (L : Nat)
    (hC : LowWordContext q L) :
    Admissible L (row1 q L) ∧ Admissible L (row2 q L) := by
  have hf : Admissible L (row1 q L) := by
    simpa only [nextWidth, hC.source_nongrowing, if_true, row1] using
      NormalizationBridge.admissible_next q L hC.admissible
  have hh : Admissible L (row2 q L) := by
    simpa only [nextWidth, hC.first_nongrowing, if_true, row2] using
      NormalizationBridge.admissible_next (row1 q L) L hf
  exact ⟨hf, hh⟩

private theorem three_cells (q : Nat → Nat) (L i : Nat)
    (hC : LowWordContext q L) (hi : i<L) :
    Cell (q i) (row1 q L i) (carry q i) (backCarry q L i)
      (carry q (i+1)) (backCarry q L (i+1)) ∧
    Cell (row1 q L i) (row2 q L i) (carry (row1 q L) i)
      (backCarry (row1 q L) L i) (carry (row1 q L) (i+1))
      (backCarry (row1 q L) L (i+1)) ∧
    Cell (row2 q L i) (row3 q L i) (carry (row2 q L) i)
      (backCarry (row2 q L) L i) (carry (row2 q L) (i+1))
      (backCarry (row2 q L) L (i+1)) := by
  obtain ⟨hf, hh⟩ := admissible_rows q L hC
  exact ⟨cell_at q L i hC.admissible hi hC.source_nongrowing,
    cell_at (row1 q L) L i hf hi hC.first_nongrowing,
    cell_at (row2 q L) L i hh hi hC.second_nongrowing⟩

def TripleNineCut (q : Nat → Nat) (L i : Nat) : Prop :=
  TripleLowCut q L i ∧ backCarry q L i=1 ∧
    backCarry (row1 q L) L i=1 ∧ backCarry (row2 q L) L i=1

private theorem four_nine_scalar
    (x f h d qb fb hb ql fl hl a b c : Nat)
    (hq : Cell x f 0 qb ql a) (hf : Cell f h 0 fb fl b)
    (hh : Cell h d 0 hb hl c) (hd : d≤9) (hx : x=4 ∨ x=9) :
    f=9 ∧ h=9 ∧ d=9 ∧ ql=0 ∧ fl=0 ∧ hl=0 ∧ a=1 ∧ b=1 ∧ c=1 := by
  rcases hq with ⟨hxb, _, hqb, hql, ha, qL, qB, qE⟩
  rcases hf with ⟨hfb, _, hfbb, hfl, hbInner, fL, fB, fE⟩
  rcases hh with ⟨hhb, _, hhbb, hhl, hc, hL, hB, hE⟩
  have qLB := quotient_bounds (x+0) ql qL
  have qBB := quotient_bounds (x+a) qb qB
  have fLB := quotient_bounds (f+0) fl fL
  have fBB := quotient_bounds (f+b) fb fB
  have hLB := quotient_bounds (h+0) hl hL
  have hBB := quotient_bounds (h+c) hb hB
  rcases hx with h4 | h9
  · have hq0 : ql=0 ∧ qb=0 := by omega
    have hfv : f=8+a := by omega
    have hf0 : fl=0 := by omega
    have hfb1 : fb=1 := by omega
    have hfv9 : f=9 ∧ a=1 ∧ b=1 := by omega
    have hhv9 : h=9 := by omega
    exact ⟨hfv9.1, hhv9, by omega, hq0.1, hf0,
      by omega, hfv9.2.1, hfv9.2.2, by omega⟩
  · have hq0 : ql=0 := by omega
    have hqb1 : qb=1 := by
      by_cases hb0 : qb=0
      · have hfv : f=18 := by omega
        have hfb1 : fl=1 ∧ fb=1 := by omega
        have hhv : h=16+b := by omega
        have hhb1 : hl=1 ∧ hb=1 := by omega
        omega
      · omega
    have hfv9 : f=9 ∧ a=1 := by omega
    have hf0 : fl=0 := by omega
    have hfb1 : fb=1 := by omega
    have hhv9 : h=9 ∧ b=1 := by omega
    exact ⟨hfv9.1, hhv9.1, by omega, hq0, hf0,
      by omega, hfv9.2, hhv9.2, by omega⟩

/-- Both4 and9 lead to the same six physical ports, with all three
intermediate/output coefficients equal9. No reflected bit is chosen. -/
theorem four_or_nine_enters_tail (q : Nat → Nat) (L i : Nat)
    (hC : LowWordContext q L) (hi : i<L)
    (hs : TripleLowCut q L i) (hx : q i=4 ∨ q i=9) :
    TripleNineCut q L (i+1) ∧
      row1 q L i=9 ∧ row2 q L i=9 ∧ row3 q L i=9 := by
  obtain ⟨cq, cf, ch⟩ := three_cells q L i hC hi
  rw [hs.1] at cq
  rw [hs.2.1] at cf
  rw [hs.2.2] at ch
  obtain ⟨hf, hh, hd, hqL, hfL, hhL, hqB, hfB, hhB⟩ :=
    four_nine_scalar _ _ _ _ _ _ _ _ _ _ _ _ _ cq cf ch (hC.whole_low i hi) hx
  exact ⟨⟨⟨hqL,hfL,hhL⟩,hqB,hfB,hhB⟩, hf, hh, hd⟩

private theorem six_scalar
    (f h d qb fb hb ql fl hl a b c : Nat)
    (hq : Cell 6 f 0 qb ql a) (hf : Cell f h 0 fb fl b)
    (hh : Cell h d 0 hb hl c) (hd : d≤9) :
    a=0 ∧ b=0 ∧ ql=0 ∧ f=12 ∧ h=4 ∧ d=8+c := by
  rcases hq with ⟨_, _, hqb, hql, ha, qL, qB, qE⟩
  rcases hf with ⟨hfb, _, hfbb, hfl, hbInner, fL, fB, fE⟩
  rcases hh with ⟨hhb, _, hhbb, hhl, hc, hL, hB, hE⟩
  have qLB := quotient_bounds (6+0) ql qL
  have qBB := quotient_bounds (6+a) qb qB
  have fLB := quotient_bounds (f+0) fl fL
  have fBB := quotient_bounds (f+b) fb fB
  have hLB := quotient_bounds (h+0) hl hL
  have hBB := quotient_bounds (h+c) hb hB
  have hq0 : ql=0 ∧ qb=0 := by omega
  have hfv : f=12+a := by omega
  have hf1 : fl=1 ∧ fb=1 := by omega
  have hhv : h=4+2*a+b := by omega
  have hh0 : hl=0 ∧ hb=0 := by omega
  exact ⟨by omega, by omega, hq0.1, by omega, by omega, by omega⟩

/-- The emitted6 arm has a strict next-coefficient bound. Its two
zero reflected ports are derived from the entire final-low condition. -/
theorem six_exit_next_le_four (q : Nat → Nat) (L i : Nat)
    (hC : LowWordContext q L) (hroom : i+1<L)
    (hs : TripleLowCut q L i) (hx : q i=6) : q (i+1)≤4 := by
  obtain ⟨cq, cf, ch⟩ := three_cells q L i hC (by omega)
  rw [hs.1, hx] at cq
  rw [hs.2.1] at cf
  rw [hs.2.2] at ch
  obtain ⟨hqb, hfb, hql, _, _, _⟩ :=
    six_scalar _ _ _ _ _ _ _ _ _ _ _ _ cq cf ch (hC.whole_low i (by omega))
  obtain ⟨nq, nf, _⟩ := three_cells q L (i+1) hC hroom
  have qB := quotient_bounds (q (i+1)+backCarry q L (i+1+1))
    (backCarry q L (i+1)) nq.back
  have fB := quotient_bounds (row1 q L (i+1)+backCarry (row1 q L) L (i+1+1))
    (backCarry (row1 q L) L (i+1)) nf.back
  have qL := quotient_bounds (q (i+1)+carry q (i+1))
    (carry q (i+1+1)) nq.low
  have qE := nq.balance
  rw [hqb] at qB qE
  rw [hfb] at fB
  rw [hql] at qL qE
  omega

def HighCellData (x f h d ql fl hl a b c : Nat) : Prop :=
  (x=14 ∧ f=9 ∧ h=9 ∧ d=9 ∧ ql=1 ∧ fl=0 ∧ hl=0 ∧ a=1 ∧ b=1 ∧ c=1) ∨
  (x=17 ∧ f=14 ∧ h=9 ∧ d=9 ∧ ql=1 ∧ fl=1 ∧ hl=0 ∧ a=0 ∧ b=1 ∧ c=1) ∨
  (x=17 ∧ f=15 ∧ h=10+b ∧ d=2*b+c ∧ ql=1 ∧ fl=1 ∧ hl=1 ∧ a=1 ∧ b≤1 ∧ c≤1) ∨
  (x=18 ∧ f=16+a ∧ h=12+2*a+b ∧ d=4+4*a+2*b+c ∧
    ql=1 ∧ fl=1 ∧ hl=1 ∧ a≤1 ∧ b≤1 ∧ c≤1 ∧ 4*a+2*b+c≤5)

def NineHighExit (q : Nat → Nat) (L i : Nat) : Prop :=
  HighCellData (q i) (row1 q L i) (row2 q L i) (row3 q L i)
    (carry q (i+1)) (carry (row1 q L) (i+1)) (carry (row2 q L) (i+1))
    (backCarry q L (i+1)) (backCarry (row1 q L) L (i+1))
    (backCarry (row2 q L) L (i+1))

private theorem tail_high_scalar
    (x f h d ql fl hl a b c : Nat)
    (hq : Cell x f 0 1 ql a) (hf : Cell f h 0 1 fl b)
    (hh : Cell h d 0 1 hl c) (hd : d≤9) (hne : x≠9) :
    HighCellData x f h d ql fl hl a b c := by
  rcases hq with ⟨hx, _, _, hql, ha, qL, qB, qE⟩
  rcases hf with ⟨hfb, _, _, hfl, hb, fL, fB, fE⟩
  rcases hh with ⟨hhb, _, _, hhl, hc, hL, hB, hE⟩
  have qLB := quotient_bounds (x+0) ql qL
  have qBB := quotient_bounds (x+a) 1 qB
  have fLB := quotient_bounds (f+0) fl fL
  have fBB := quotient_bounds (f+b) 1 fB
  have hLB := quotient_bounds (h+0) hl hL
  have hBB := quotient_bounds (h+c) 1 hB
  have hx10 : 10≤x := by omega
  have hql1 : ql=1 := by omega
  by_cases hf9 : f=9
  · exact Or.inl ⟨by omega,hf9,by omega,by omega,hql1,
      by omega,by omega,by omega,by omega,by omega⟩
  · have hf10 : 10≤f := by omega
    have hfl1 : fl=1 := by omega
    have hx17 : x=17 ∨ x=18 := by omega
    rcases hx17 with h17 | h18
    · by_cases ha0 : a=0
      · exact Or.inr (Or.inl ⟨h17,by omega,by omega,by omega,
          hql1,hfl1,by omega,ha0,by omega,by omega⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h17,by omega,by omega,by omega,
          hql1,hfl1,by omega,by omega,hb,hc⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h18,by omega,by omega,by omega,
        hql1,hfl1,by omega,ha,hb,hc,by omega⟩))

/-- A genuine first non-nine from the six physical ports has only14,
17, or18, with the complete correlated output and reflected-port data. -/
theorem triple_nine_high_exit (q : Nat → Nat) (L i : Nat)
    (hC : LowWordContext q L) (hi : i<L)
    (hs : TripleNineCut q L i) (hne : q i≠9) : NineHighExit q L i := by
  obtain ⟨cq,cf,ch⟩ := three_cells q L i hC hi
  rw [hs.1.1,hs.2.1] at cq
  rw [hs.1.2.1,hs.2.2.1] at cf
  rw [hs.1.2.2,hs.2.2.2] at ch
  exact tail_high_scalar _ _ _ _ _ _ _ _ _ _ cq cf ch (hC.whole_low i hi) hne

private theorem high_cell_heads (x f h d ql fl hl a b c : Nat)
    (hc : HighCellData x f h d ql fl hl a b c) :
    x=14 ∨ x=17 ∨ x=18 := by
  rcases hc with h14 | h17 | h17 | h18
  · exact Or.inl h14.1
  · exact Or.inr (Or.inl h17.1)
  · exact Or.inr (Or.inl h17.1)
  · exact Or.inr (Or.inr h18.1)

private theorem first_not_nine (G : Nat → Nat) (a n : Nat)
    (hstop : G (a+n)≠9) :
    ∃ j, a≤j ∧ j≤a+n ∧ G j≠9 ∧ (∀ k, a≤k → k<j → G k=9) := by
  induction n generalizing a with
  | zero =>
      refine ⟨a, by omega, by omega, ?_, ?_⟩
      · simpa only [Nat.add_zero] using hstop
      · intro k hk hk'; omega
  | succ n ih =>
      by_cases hfirst : G a=9
      · have hlast : G (a+1+n)≠9 := by
          have heq : a+1+n=a+(n+1) := by omega
          simpa only [heq] using hstop
        obtain ⟨j, hj0, hj1, hne, hprior⟩ := ih (a+1) hlast
        refine ⟨j, by omega, by omega, hne, ?_⟩
        intro k hk hk'
        by_cases heq : k=a
        · simpa only [heq] using hfirst
        · exact hprior k (by omega) hk'
      · exact ⟨a, by omega, by omega, hfirst, by intro k hk hk'; omega⟩

private theorem tail_walk (q : Nat → Nat) (L a n : Nat)
    (hC : LowWordContext q L) (hs : TripleNineCut q L a)
    (hroom : a+n≤L) (hband : ∀ i, a≤i → i<a+n → q i=9) :
    TripleNineCut q L (a+n) ∧
    (∀ i, a≤i → i<a+n → TripleNineCut q L i ∧
      row1 q L i=9 ∧ row2 q L i=9 ∧ row3 q L i=9) := by
  revert hroom hband
  induction n with
  | zero =>
      intro hroom hband
      refine ⟨?_, ?_⟩
      · simpa only [Nat.add_zero] using hs
      · intro i hi hi'; omega
  | succ n ih =>
      intro hroom hband
      obtain ⟨hcut,hprior⟩ := ih (by omega)
        (by intro i hi hi'; exact hband i hi (by omega))
      obtain ⟨hnext,hf,hh,hd⟩ := four_or_nine_enters_tail q L (a+n) hC
        (by omega) hcut.1 (Or.inr (hband (a+n) (by omega) (by omega)))
      refine ⟨?_, ?_⟩
      · simpa only [Nat.add_assoc] using hnext
      · intro i hi hi'
        by_cases hlt : i<a+n
        · exact hprior i hi hlt
        · have heq : i=a+n := by omega
          simpa only [heq] using
            (show TripleNineCut q L (a+n) ∧ row1 q L (a+n)=9 ∧
              row2 q L (a+n)=9 ∧ row3 q L (a+n)=9 from ⟨hcut,hf,hh,hd⟩)

def NineToHigh (q : Nat → Nat) (L a k : Nat) : Prop :=
  ∃ m, a≤m ∧ m≤k ∧ 2*m<L ∧
    (∀ i, a≤i → i<m → q i=9 ∧ TripleNineCut q L i ∧
      row1 q L i=9 ∧ row2 q L i=9 ∧ row3 q L i=9) ∧
    TripleNineCut q L m ∧ NineHighExit q L m

/-- The arbitrary nine interval reaches the already supplied later high
cell, or an earlier high cell. It is not an independently selected row. -/
theorem nine_tail_reaches_high (q : Nat → Nat) (L a k : Nat)
    (hC : LowWordContext q L) (hs : TripleNineCut q L a)
    (hak : a≤k) (hk : 2*k<L) (hhigh : 10≤q k) : NineToHigh q L a k := by
  have idx : a+(k-a)=k := by omega
  obtain ⟨m,ham,hmk,hne,hband⟩ := first_not_nine q a (k-a)
    (by rw [idx]; omega)
  have mi : a+(m-a)=m := by omega
  obtain ⟨hc,hw⟩ := tail_walk q L a (m-a) hC hs (by omega)
    (by intro i hi hi'; exact hband i hi (by omega))
  rw [mi] at hc hw
  have he := triple_nine_high_exit q L m hC (by omega) hc hne
  refine ⟨m,ham,by omega,by omega,?_,hc,he⟩
  intro i hi hi'
  exact ⟨hband i hi hi', hw i hi hi'⟩

private theorem fourteen_following_high (q : Nat → Nat) (L i : Nat)
    (hC : LowWordContext q L) (hroom : i+1<L)
    (he : NineHighExit q L i) (h14 : q i=14) : 14≤q (i+1) := by
  have hports : carry q (i+1)=1 ∧ backCarry q L (i+1)=1 ∧
      backCarry (row1 q L) L (i+1)=1 := by
    rcases he with h14data | h17 | h17 | h18
    · rcases h14data with ⟨_,_,_,_,hl,_,_,ha,hb,_⟩
      exact ⟨hl,ha,hb⟩
    all_goals omega
  obtain ⟨cq,cf,_⟩ := three_cells q L (i+1) hC hroom
  have qL := quotient_bounds (q (i+1)+carry q (i+1))
    (carry q (i+1+1)) cq.low
  have qB := quotient_bounds (q (i+1)+backCarry q L (i+1+1))
    (backCarry q L (i+1)) cq.back
  have fB := quotient_bounds (row1 q L (i+1)+backCarry (row1 q L) L (i+1+1))
    (backCarry (row1 q L) L (i+1)) cf.back
  have hqb := cq.next_back_bit
  have hfb := cf.next_back_bit
  have hql := cq.next_low_bit
  have qE := cq.balance
  rw [hports.1] at qL qE
  rw [hports.2.1] at qB qE
  rw [hports.2.2] at fB
  omega

def GrowingPhase (G : Nat → Nat) (W i v : Nat) : Prop :=
  G i+9=v+9*carry G (i+1) ∧ backCarry G W i=carry G (i+1)

def phaseValue (v n : Nat) : Nat := if n%2=0 then v else 27-v

private theorem phase_step (v n : Nat) (hv : v=13 ∨ v=18) :
    phaseValue v (n+1)=27-phaseValue v n := by
  have hn : n%2=0 ∨ n%2=1 := by omega
  rcases hv with rfl | rfl <;> rcases hn with hn | hn
  all_goals simp [phaseValue, Nat.add_mod, hn]

private theorem phase_range (v n : Nat) (hv : v=13 ∨ v=18) :
    phaseValue v n=9 ∨ phaseValue v n=13 ∨
      phaseValue v n=14 ∨ phaseValue v n=18 := by
  rcases hv with rfl | rfl <;> by_cases hn : n%2=0
  all_goals simp [phaseValue, hn]

private theorem growing_balance (G q : Nat → Nat) (W i : Nat)
    (ha : Admissible W G) (hi0 : 0<i) (hi : i<W)
    (hg : carry G W=1) (hm : ∀ r, r<W → nextColumns G W r=q r) :
    q i+10*(carry G (i+1)+backCarry G W (i-1))=
      G i+G (i-1)+carry G i+backCarry G W i := by
  have he := next_column_overflow_interior G W i hi0 hi ha.2.2.2.1 hg
  have idx : W-i+1=W-(i-1) := by omega
  rw [hm i hi, idx] at he
  exact he

private theorem growing_back (G : Nat → Nat) (W i : Nat)
    (ha : Admissible W G) (hi : i<W) :
    backCarry G W i=(G i+backCarry G W (i+1))/10 := by
  have he := (folded_carry_transition G W i hi ha.2.2.2.1).2
  have idx : W-(i+1)=W-1-i := by omega
  simpa only [backCarry,idx] using he

private theorem phase_scalar (x b bn ln v : Nat)
    (hx : x≤18) (hb : b≤1) (hbn : bn≤1) (_hln : ln≤1)
    (hback : b=(x+bn)/10) (he : x+b+v=18+10*ln)
    (hv : v=9 ∨ v=13 ∨ v=14 ∨ v=18) :
    x+9=27-v+9*ln ∧ b=ln := by
  have hB := quotient_bounds (x+bn) b hback
  have same : b=ln := by
    rcases hv with h9 | h13 | h14 | h18
    all_goals by_cases hz : ln=0 <;> omega
  exact ⟨by omega,same⟩

private theorem growing_phase_step (G q : Nat → Nat) (W i v : Nat)
    (ha : Admissible W G) (hg : carry G W=1)
    (hm : ∀ r, r<W → nextColumns G W r=q r)
    (hi : i+1<W) (hp : GrowingPhase G W i v)
    (hv : v=9 ∨ v=13 ∨ v=14 ∨ v=18) (hn : q (i+1)=9) :
    GrowingPhase G W (i+1) (27-v) := by
  have he := growing_balance G q W (i+1) ha (by omega) hi hg hm
  have idx : i+1-1=i := by omega
  rw [idx,hn,hp.2] at he
  have hB := growing_back G W (i+1) ha hi
  have hb := backCarry_bounded G W (i+1) ha.2.2.1
  have hbn := backCarry_bounded G W (i+1+1) ha.2.2.1
  have hln := carry_bounded G W ha.2.2.1 (i+1+1) (by omega)
  have hscalar : G (i+1)+backCarry G W (i+1)+v=
      18+10*carry G (i+1+1) := by
    have hprev := hp.1
    omega
  exact phase_scalar _ _ _ _ _ (ha.2.2.1 (i+1) hi) hb hbn hln hB hscalar hv

/-- Arbitrary-length pullback through the SAME growing edge. The phase
alternates13/14 or18/9, and both aligned source-nine orientations remain. -/
theorem growing_nine_phase_walk (G q : Nat → Nat) (W a n v : Nat)
    (ha : Admissible W G) (hg : carry G W=1)
    (hm : ∀ r, r<W → nextColumns G W r=q r)
    (hs : GrowingPhase G W a v) (hv : v=13 ∨ v=18)
    (hroom : a+n<W) (hband : ∀ i, a<i → i≤a+n → q i=9) :
    GrowingPhase G W (a+n) (phaseValue v n) := by
  revert hroom hband
  induction n with
  | zero =>
      intro hroom hband
      simpa only [Nat.add_zero,phaseValue,Nat.zero_mod,if_pos rfl] using hs
  | succ n ih =>
      intro hroom hband
      have hp := ih (by omega) (by intro i hi hi'; exact hband i hi (by omega))
      have hn := growing_phase_step G q W (a+n) (phaseValue v n) ha hg hm
        (by omega) hp (phase_range v n hv)
        (hband (a+n+1) (by omega) (by omega))
      rw [← phase_step v n hv] at hn
      simpa only [Nat.add_assoc] using hn

private theorem high_phase_scalar (x l b bn ln v y : Nat)
    (hx : x≤18) (hl : l≤1) (hb : b≤1) (hbn : bn≤1) (hln : ln≤1)
    (hback : b=(x+bn)/10) (hlow : ln=(x+l)/10)
    (he : y+10*ln+9=x+v+b)
    (hv : v=9 ∨ v=13 ∨ v=14 ∨ v=18)
    (hy : y=14 ∨ y=17 ∨ y=18) :
    (v=13 ∧ y=14 ∧ x=9 ∧ ln=0 ∧ b=1) ∨
    (v=14 ∧ y=14 ∧ ((x=9 ∧ ln=0 ∧ b=0) ∨ (x=18 ∧ ln=1 ∧ b=1))) ∨
    (v=18 ∧
      ((y=14 ∧ ((x=5 ∧ ln=0 ∧ b=0) ∨ (x=14 ∧ ln=1 ∧ b=1))) ∨
       (y=17 ∧ ((x=8 ∧ ln=0 ∧ b=0) ∨ (x=17 ∧ ln=1 ∧ b=1))) ∨
       (y=18 ∧ ((x=9 ∧ ln=0 ∧ b=0) ∨ (x=18 ∧ ln=1 ∧ b=1))))) := by
  have hB := quotient_bounds (x+bn) b hback
  have hL := quotient_bounds (x+l) ln hlow
  rcases hv with h9 | h13 | h14 | h18
  · rcases hy with hy | hy | hy <;> by_cases hz : ln=0 <;> omega
  · have yy : y=14 := by
      rcases hy with hy | hy | hy
      · exact hy
      all_goals by_cases hz : ln=0 <;> omega
    have hSum : x+b=10*ln+10 := by
      have he' := he
      rw [yy,h13] at he'
      omega
    have hTop : x+b≤19 := Nat.add_le_add hx hb
    have hln0 : ln=0 := by omega
    have hTen : x+b=10 := by
      simpa only [hln0,Nat.mul_zero,Nat.zero_add] using hSum
    have hx9 : x=9 := by omega
    have hb1 : b=1 := by omega
    exact Or.inl ⟨h13,yy,hx9,hln0,hb1⟩
  · have yy : y=14 := by
      rcases hy with hy | hy | hy
      · exact hy
      all_goals by_cases hz : ln=0 <;> omega
    refine Or.inr (Or.inl ⟨h14,yy,?_⟩)
    by_cases hz : ln=0
    · exact Or.inl ⟨by omega,hz,by omega⟩
    · exact Or.inr ⟨by omega,by omega,by omega⟩
  · refine Or.inr (Or.inr ⟨h18,?_⟩)
    rcases hy with hy | hy | hy
    · refine Or.inl ⟨hy,?_⟩
      by_cases hz : ln=0
      · exact Or.inl ⟨by omega,hz,by omega⟩
      · exact Or.inr ⟨by omega,by omega,by omega⟩
    · refine Or.inr (Or.inl ⟨hy,?_⟩)
      by_cases hz : ln=0
      · exact Or.inl ⟨by omega,hz,by omega⟩
      · exact Or.inr ⟨by omega,by omega,by omega⟩
    · refine Or.inr (Or.inr ⟨hy,?_⟩)
      by_cases hz : ln=0
      · exact Or.inl ⟨by omega,hz,by omega⟩
      · exact Or.inr ⟨by omega,by omega,by omega⟩

private theorem zero_one_nine_next_low (G q : Nat → Nat) (W i : Nat)
    (ha : Admissible W G) (hg : carry G W=1)
    (hm : ∀ r, r<W → nextColumns G W r=q r)
    (hi : i+1<W) (hx : G i=9) (hl : carry G (i+1)=0)
    (hb : backCarry G W i=1) : q (i+1)≤9 := by
  have he := growing_balance G q W (i+1) ha (by omega) hi hg hm
  have idx : i+1-1=i := by omega
  rw [idx,hx,hl,hb] at he
  have hQ := quotient_bounds (G (i+1)+carry G (i+1))
    (carry G (i+1+1)) ((folded_carry_transition G W (i+1) hi ha.2.2.2.1).1)
  rw [hl] at hQ
  have hbit := backCarry_bounded G W (i+1) ha.2.2.1
  omega

def GrowingHighCell (G q : Nat → Nat) (W i v : Nat) : Prop :=
  (v=14 ∧ q i=14 ∧
    ((G i=9 ∧ carry G (i+1)=0 ∧ backCarry G W i=0) ∨
     (G i=18 ∧ carry G (i+1)=1 ∧ backCarry G W i=1))) ∨
  (v=18 ∧
    ((q i=14 ∧ ((G i=5 ∧ carry G (i+1)=0 ∧ backCarry G W i=0) ∨
                 (G i=14 ∧ carry G (i+1)=1 ∧ backCarry G W i=1))) ∨
     (q i=17 ∧ ((G i=8 ∧ carry G (i+1)=0 ∧ backCarry G W i=0) ∨
                 (G i=17 ∧ carry G (i+1)=1 ∧ backCarry G W i=1))) ∨
     (q i=18 ∧ ((G i=9 ∧ carry G (i+1)=0 ∧ backCarry G W i=0) ∨
                 (G i=18 ∧ carry G (i+1)=1 ∧ backCarry G W i=1)))))

private theorem growing_high_cell (G q : Nat → Nat) (W i v : Nat)
    (ha : Admissible W G) (hg : carry G W=1)
    (hm : ∀ r, r<W → nextColumns G W r=q r)
    (hC : LowWordContext q (W+1)) (hi0 : 0<i) (hi : i+1<W)
    (hp : GrowingPhase G W (i-1) v)
    (hv : v=9 ∨ v=13 ∨ v=14 ∨ v=18)
    (hE : NineHighExit q (W+1) i) : GrowingHighCell G q W i v := by
  have he := growing_balance G q W i ha hi0 (by omega) hg hm
  have idx : i-1+1=i := by omega
  have hPrev := hp.1
  have hBack := hp.2
  rw [idx] at hPrev hBack
  rw [hBack] at he
  have hrel : q i+10*carry G (i+1)+9=G i+v+backCarry G W i := by omega
  have hbitsL := carry_bounded G W ha.2.2.1 i (by omega)
  have hbitsN := carry_bounded G W ha.2.2.1 (i+1) (by omega)
  have hbitsB := backCarry_bounded G W i ha.2.2.1
  have hbitsBN := backCarry_bounded G W (i+1) ha.2.2.1
  have hlow := (folded_carry_transition G W i (by omega) ha.2.2.2.1).1
  have hback := growing_back G W i ha (by omega)
  have heads := high_cell_heads _ _ _ _ _ _ _ _ _ _ hE
  have hc := high_phase_scalar _ _ _ _ _ _ _ (ha.2.2.1 i (by omega))
    hbitsL hbitsB hbitsBN hbitsN hback hlow hrel hv heads
  rcases hc with hbad | h14 | h18
  · have nextLow := zero_one_nine_next_low G q W i ha hg hm hi
      hbad.2.2.1 hbad.2.2.2.1 hbad.2.2.2.2
    have nextHigh := fourteen_following_high q (W+1) i hC (by omega) hE hbad.2.1
    omega
  · exact Or.inl h14
  · exact Or.inr h18

private theorem odd_centre_tail (q : Nat → Nat) (L i : Nat)
    (hC : LowWordContext q L) (hwidth : L=2*i+1)
    (hcut : TripleNineCut q L i) (he : NineHighExit q L i) :
    q i=18 ∧ row1 q L i=16 ∧ row2 q L i=12 ∧ row3 q L i=4 := by
  obtain ⟨hf,_⟩ := admissible_rows q L hC
  have hi : i<L := by omega
  have hidx : i=L-1-i := by omega
  have qe := hC.admissible.2.2.2.2 i hi hidx
  have fe := hf.2.2.2.2 i hi hidx
  have ref : L-(i+1)=i := by omega
  have ba : backCarry q L (i+1)=0 := by
    simpa only [backCarry,ref] using hcut.1.1
  have bb : backCarry (row1 q L) L (i+1)=0 := by
    simpa only [backCarry,ref] using hcut.1.2.1
  have bc : backCarry (row2 q L) L (i+1)=0 := by
    simpa only [backCarry,ref] using hcut.1.2.2
  rcases he with h14 | h17 | h17 | h18
  · have f9 := h14.2.1
    rw [f9] at fe
    omega
  · have q17 := h17.1
    rw [q17] at qe
    omega
  · have q17 := h17.1
    rw [q17] at qe
    omega
  · have f := h18.2.1
    have h := h18.2.2.1
    have d := h18.2.2.2.1
    rw [ba] at f
    rw [ba,bb] at h
    rw [ba,bb,bc] at d
    exact ⟨h18.1,by omega,by omega,by omega⟩

def FirstHighLanguage (G q : Nat → Nat) (W j k : Nat) : Prop :=
  ∃ m, j<m ∧ m≤k ∧ 2*m<W+1 ∧
    (∀ i, j<i → i<m → q i=9 ∧ TripleNineCut q (W+1) i ∧
      row1 q (W+1) i=9 ∧ row2 q (W+1) i=9 ∧ row3 q (W+1) i=9 ∧
      GrowingPhase G W i (phaseValue (q j+9) (i-j))) ∧
    TripleNineCut q (W+1) m ∧ NineHighExit q (W+1) m ∧
    GrowingHighCell G q W m (phaseValue (q j+9) (m-1-j)) ∧
    (q j=4 → q m=14 ∧ (m-j)%2=0) ∧
    (q j=9 → (m-j)%2=1) ∧
    (W=2*m → q j=9 ∧ q m=18 ∧ row1 q (W+1) m=16 ∧
      row2 q (W+1) m=12 ∧ row3 q (W+1) m=4)

/-- The retained later high is reached by an arbitrary exact nine band.
Entry4 forces first high14 at even distance. Entry9 has odd distance and
retains all three high heads14/17/18 and both source-nine orientations.
This is a residual language, not an orbit exclusion. -/
theorem four_nine_first_high_language (G q : Nat → Nat) (W j k : Nat)
    (ha : Admissible W G) (hg : carry G W=1)
    (hm : ∀ r, r<W → nextColumns G W r=q r)
    (hC : LowWordContext q (W+1)) (hj : 2≤j)
    (hs : TripleLowCut q (W+1) j) (hx : q j=4 ∨ q j=9)
    (hG : G j=q j+9) (hGL : carry G (j+1)=1) (hGB : backCarry G W j=1)
    (hjk : j<k) (hk : 2*k<W+1) (hhigh : 10≤q k) :
    FirstHighLanguage G q W j k := by
  have hv : q j+9=13 ∨ q j+9=18 := by rcases hx with hx | hx <;> omega
  have hphase : GrowingPhase G W j (q j+9) := by
    exact ⟨by rw [hG,hGL], by rw [hGB,hGL]⟩
  have start := (four_or_nine_enters_tail q (W+1) j hC (by omega) hs hx).1
  obtain ⟨m,hjm,hmk,hmhalf,hband,hcut,hexit⟩ :=
    nine_tail_reaches_high q (W+1) (j+1) k hC start (by omega) hk hhigh
  have hmi : j+(m-1-j)=m-1 := by omega
  have priorPhase := growing_nine_phase_walk G q W j (m-1-j) (q j+9)
    ha hg hm hphase hv (by omega) (by
      intro i hi hi'
      exact (hband i (by omega) (by omega)).1)
  rw [hmi] at priorPhase
  have gexit := growing_high_cell G q W m (phaseValue (q j+9) (m-1-j))
    ha hg hm hC (by omega) (by omega) priorPhase
    (phase_range (q j+9) (m-1-j) hv) hexit
  refine ⟨m,by omega,hmk,hmhalf,?_,hcut,hexit,gexit,?_,?_,?_⟩
  · intro i hi hi'
    have idx : j+(i-j)=i := by omega
    have p := growing_nine_phase_walk G q W j (i-j) (q j+9)
      ha hg hm hphase hv (by omega) (by
        intro r hr hr'
        exact (hband r (by omega) (by omega)).1)
    rw [idx] at p
    have v := hband i (by omega) hi'
    exact ⟨v.1,v.2.1,v.2.2.1,v.2.2.2.1,v.2.2.2.2,p⟩
  · intro h4
    have hn : (m-1-j)%2=1 := by
      by_cases hz : (m-1-j)%2=0
      · have pv : phaseValue (q j+9) (m-1-j)=13 := by simp [phaseValue,hz,h4]
        rcases gexit with h14 | h18
        · have bad := h14.1; omega
        · have bad := h18.1; omega
      · omega
    have pv : phaseValue (q j+9) (m-1-j)=14 := by simp [phaseValue,hn,h4]
    have hqm : q m=14 := by
      rcases gexit with h14 | h18
      · exact h14.2.1
      · have bad := h18.1; omega
    have hdiff : m-j=(m-1-j)+1 := by omega
    exact ⟨hqm, by simp [hdiff,Nat.add_mod,hn]⟩
  · intro h9
    have hn : (m-1-j)%2=0 := by
      by_cases hz : (m-1-j)%2=0
      · exact hz
      · have pv : phaseValue (q j+9) (m-1-j)=9 := by simp [phaseValue,hz,h9]
        rcases gexit with h14 | h18
        · have bad := h14.1; omega
        · have bad := h18.1; omega
    have hdiff : m-j=(m-1-j)+1 := by omega
    simp [hdiff,Nat.add_mod,hn]
  · intro hwidth
    have centre := odd_centre_tail q (W+1) m hC (by omega) hcut hexit
    have h9 : q j=9 := by
      rcases hx with h4 | h9
      · have pvCases : phaseValue (q j+9) (m-1-j)=13 ∨
            phaseValue (q j+9) (m-1-j)=14 := by
          by_cases hz : (m-1-j)%2=0
          · exact Or.inl (by simp [phaseValue,hz,h4])
          · exact Or.inr (by simp [phaseValue,hz,h4])
        rcases gexit with h14 | h18
        · have qm := h14.2.1
          omega
        · have pv := h18.1
          omega
      · exact h9
    exact ⟨h9,centre⟩

#print axioms four_or_nine_enters_tail
#print axioms six_exit_next_le_four
#print axioms triple_nine_high_exit
#print axioms nine_tail_reaches_high
#print axioms growing_nine_phase_walk
#print axioms four_nine_first_high_language

end Direct196Nongrowth.KFourPositiveSmallExitCore
