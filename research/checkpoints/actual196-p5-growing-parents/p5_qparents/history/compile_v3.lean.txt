import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-! Complete same-row predecessor profiles for the growing-P5 lane's
three Q prefixes. Saved rows2593--2595 identify the target clauses; this
proof uses the original admissible dynamics and retains every actual
low/reflected carry through index5. No saved rank or occurrence is assumed. -/
namespace P196.Direct196Nongrowth.FourteenNineFiveQParents
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization DecimalZeroGap
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

def TailCase (a b : Nat) : Prop :=
  (a=4 ∧ (b=9 ∨ b=18)) ∨ (a=13 ∧ b=18)

def NongrowingProfile (r : Nat → Nat) (N a b : Nat) : Prop :=
  carry r N=0 ∧ r 0=7 ∧ r 1=4 ∧ r 2=12 ∧
  carry r 1=0 ∧ carry r 2=0 ∧ carry r 3=1 ∧
  backCarry r N 1=0 ∧ backCarry r N 2=1 ∧ backCarry r N 3=1 ∧
  ((a=4 ∧ b=9 ∧ r 3=11 ∧ r 4=14 ∧ carry r 4=1 ∧ carry r 5=1 ∧
      backCarry r N 4=1 ∧ backCarry r N 5=0) ∨
   (a=4 ∧ b=18 ∧ r 3=11 ∧ r 4=18 ∧ carry r 4=1 ∧ carry r 5=1 ∧
      backCarry r N 4=1 ∧ backCarry r N 5=1) ∨
   (a=13 ∧ b=18 ∧ r 3=16 ∧ r 4=8 ∧ carry r 4=1 ∧ carry r 5=0 ∧
      backCarry r N 4=0 ∧ backCarry r N 5=1))

private theorem fringe_carries (r : Nat → Nat) (N i : Nat)
    (hr : Admissible N r) (hi : i < N) :
    carry r (i+1) = (r i + carry r i) / 10 ∧
      backCarry r N i = (r i + backCarry r N (i+1)) / 10 := by
  have hIndex : N-1-i = N-(i+1) := by omega
  simpa only [backCarry, hIndex] using
    folded_carry_transition r N i hi hr.2.2.2.1

private theorem nongrowing_equation (r : Nat → Nat) (N i : Nat)
    (hr : Admissible N r) (hi : i < N) (hZero : carry r N=0) :
    nextColumns r N i + 10 * (carry r (i+1) + backCarry r N i) =
      2 * r i + carry r i + backCarry r N (i+1) := by
  have hIndex : N-1-i = N-(i+1) := by omega
  simpa only [backCarry, hIndex] using
    next_column_no_overflow r N i hi hr.2.2.2.1 hZero

private theorem scalar_zero (x c d : Nat) (_hx : x≤18) (_hc : c≤1) (_hd : d≤1)
    (_he : 14+10*c=2*x+d) (_hl : c=x/10) (_hr : 0=(x+d)/10) :
    x=7 ∧ c=0 ∧ d=0 := by omega

private theorem scalar_growing_impossible (x c : Nat)
    (_he : 14+10*c=x+1) (_hl : c=x/10) : False := by omega

private theorem scalar_one (x c d : Nat) (_hx : x≤18) (_hc : c≤1) (_hd : d≤1)
    (_he : 9+10*c=2*x+d) (_hl : c=x/10) (_hr : 0=(x+d)/10) :
    x=4 ∧ c=0 ∧ d=1 := by omega

private theorem scalar_two (x c d : Nat) (_hx : x≤18) (_hc : c≤1) (_hd : d≤1)
    (_he : 5+10*(c+1)=2*x+d) (_hl : c=x/10) (_hr : 1=(x+d)/10) :
    x=12 ∧ c=1 ∧ d=1 := by omega

private theorem scalar_three_four (x c d : Nat) (_hx : x≤18)
    (_hc : c≤1) (_hd : d≤1) (_he : 4+10*(c+1)=2*x+1+d)
    (_hl : c=(x+1)/10) (_hr : 1=(x+d)/10) :
    x=11 ∧ c=1 ∧ d=1 := by omega

private theorem scalar_three_thirteen (x c d : Nat) (_hx : x≤18)
    (_hc : c≤1) (_hd : d≤1) (_he : 13+10*(c+1)=2*x+1+d)
    (_hl : c=(x+1)/10) (_hr : 1=(x+d)/10) :
    x=16 ∧ c=1 ∧ d=0 := by omega

private theorem scalar_four_nine (x c d : Nat) (_hx : x≤18)
    (_hc : c≤1) (_hd : d≤1) (_he : 9+10*(c+1)=2*x+1+d)
    (_hl : c=(x+1)/10) (_hr : 1=(x+d)/10) :
    x=14 ∧ c=1 ∧ d=0 := by omega

private theorem scalar_four_eighteen_high (x c d : Nat) (_hx : x≤18)
    (_hc : c≤1) (_hd : d≤1) (_he : 18+10*(c+1)=2*x+1+d)
    (_hl : c=(x+1)/10) (_hr : 1=(x+d)/10) :
    x=18 ∧ c=1 ∧ d=1 := by omega

private theorem scalar_four_eighteen_low (x c d : Nat) (_hx : x≤18)
    (_hc : c≤1) (_hd : d≤1) (_he : 18+10*c=2*x+1+d)
    (_hl : c=(x+1)/10) (_hr : 0=(x+d)/10) :
    x=8 ∧ c=0 ∧ d=1 := by omega

/-- Every actual predecessor of one of the three Q words is nongrowing,
with the exact corresponding R word and all its first five carry ports. -/
theorem raw_fourteen_nine_five_r_profile (r : Nat → Nat) (N a b : Nat)
    (hr : Admissible N r) (hN : 5≤N) (hTail : TailCase a b)
    (hWord : nextColumns r N 0=14 ∧ nextColumns r N 1=9 ∧
      nextColumns r N 2=5 ∧ nextColumns r N 3=a ∧ nextColumns r N 4=b) :
    NongrowingProfile r N a b := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := hWord
  have hi (i : Nat) (h : i<5) : i<N := Nat.lt_of_lt_of_le h hN
  have hrB (i : Nat) (h : i<5) : r i≤18 := hr.2.2.1 i (hi i h)
  have hcB (i : Nat) (h : i≤5) : carry r i≤1 :=
    carry_bounded r N hr.2.2.1 i (Nat.le_trans h hN)
  have hbB (i : Nat) : backCarry r N i≤1 :=
    backCarry_bounded r N i hr.2.2.1
  have hc0 : carry r 0=0 := rfl
  have hr0 := fringe_carries r N 0 hr (hi 0 (by decide))
  have hr1 := fringe_carries r N 1 hr (hi 1 (by decide))
  have hr2 := fringe_carries r N 2 hr (hi 2 (by decide))
  have hr3 := fringe_carries r N 3 hr (hi 3 (by decide))
  have hr4 := fringe_carries r N 4 hr (hi 4 (by decide))
  have hZero : carry r N=0 := by
    by_cases hZero : carry r N=0
    · exact hZero
    · have ht := carry_bounded r N hr.2.2.1 N (Nat.le_refl N)
      have hGrow : carry r N=1 := by omega
      have he := next_column_overflow_outer r N hr.1 hGrow
      have hLow := hr0.1
      simp only [h0,hc0,Nat.add_zero] at he hLow
      exact False.elim (scalar_growing_impossible (r 0) (carry r 1) he hLow)
  have hb0 : backCarry r N 0=0 := by
    simpa only [backCarry,Nat.sub_zero] using hZero
  have e0 := nongrowing_equation r N 0 hr (hi 0 (by decide)) hZero
  have e1 := nongrowing_equation r N 1 hr (hi 1 (by decide)) hZero
  have e2 := nongrowing_equation r N 2 hr (hi 2 (by decide)) hZero
  have e3 := nongrowing_equation r N 3 hr (hi 3 (by decide)) hZero
  have e4 := nongrowing_equation r N 4 hr (hi 4 (by decide)) hZero
  simp only [h0,hb0,hc0,Nat.add_zero,Nat.zero_add] at e0 hr0
  obtain ⟨r0,c1,d1⟩ := scalar_zero (r 0) (carry r 1) (backCarry r N 1)
    (hrB 0 (by decide)) (hcB 1 (by decide)) (hbB 1) e0 hr0.1 hr0.2
  simp only [h1,c1,d1,Nat.add_zero] at e1 hr1
  obtain ⟨r1,c2,d2⟩ := scalar_one (r 1) (carry r 2) (backCarry r N 2)
    (hrB 1 (by decide)) (hcB 2 (by decide)) (hbB 2) e1 hr1.1 hr1.2
  simp only [h2,c2,d2,Nat.add_zero] at e2 hr2
  obtain ⟨r2,c3,d3⟩ := scalar_two (r 2) (carry r 3) (backCarry r N 3)
    (hrB 2 (by decide)) (hcB 3 (by decide)) (hbB 3) e2 hr2.1 hr2.2
  refine ⟨hZero,r0,r1,r2,c1,c2,c3,d1,d2,d3,?_⟩
  rcases hTail with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · simp only [h3,ha,c3,d3,Nat.add_zero] at e3 hr3
    obtain ⟨r3,c4,d4⟩ := scalar_three_four (r 3) (carry r 4) (backCarry r N 4)
      (hrB 3 (by decide)) (hcB 4 (by decide)) (hbB 4) e3 hr3.1 hr3.2
    rcases hb with hb | hb
    · simp only [h4,hb,c4,d4,Nat.add_zero] at e4 hr4
      obtain ⟨r4,c5,d5⟩ := scalar_four_nine (r 4) (carry r 5) (backCarry r N 5)
        (hrB 4 (by decide)) (hcB 5 (by decide)) (hbB 5) e4 hr4.1 hr4.2
      exact Or.inl ⟨ha,hb,r3,r4,c4,c5,d4,d5⟩
    · simp only [h4,hb,c4,d4,Nat.add_zero] at e4 hr4
      obtain ⟨r4,c5,d5⟩ := scalar_four_eighteen_high (r 4) (carry r 5)
        (backCarry r N 5) (hrB 4 (by decide)) (hcB 5 (by decide)) (hbB 5)
        e4 hr4.1 hr4.2
      exact Or.inr (Or.inl ⟨ha,hb,r3,r4,c4,c5,d4,d5⟩)
  · simp only [h3,ha,c3,d3,Nat.add_zero] at e3 hr3
    obtain ⟨r3,c4,d4⟩ := scalar_three_thirteen (r 3) (carry r 4) (backCarry r N 4)
      (hrB 3 (by decide)) (hcB 4 (by decide)) (hbB 4) e3 hr3.1 hr3.2
    simp only [h4,hb,c4,d4,Nat.add_zero] at e4 hr4
    obtain ⟨r4,c5,d5⟩ := scalar_four_eighteen_low (r 4) (carry r 5)
      (backCarry r N 5) (hrB 4 (by decide)) (hcB 5 (by decide)) (hbB 5)
      e4 hr4.1 hr4.2
    exact Or.inr (Or.inr ⟨ha,hb,r3,r4,c4,c5,d4,d5⟩)

private theorem output_width_nine (q : Nat → Nat) (L a b : Nat)
    (hq : Admissible L q) (hL : 5≤L) (hTail : TailCase a b)
    (hWord : q 0=14 ∧ q 1=9 ∧ q 2=5 ∧ q 3=a ∧ q 4=b) : 9≤L := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := hWord
  have ha : a=4 ∨ a=13 := by rcases hTail with h | h <;> simp [h.1]
  have hb : b=9 ∨ b=18 := by
    rcases hTail with h | h
    · exact h.2
    · exact Or.inr h.2
  by_cases h5 : L=5
  · have h := hq.2.2.2.1 0 (by omega)
    have he : q 0=q 4 := by simpa only [h5] using h
    omega
  · by_cases h6 : L=6
    · have h := hq.2.2.2.1 2 (by omega)
      have he : q 2=q 3 := by simpa only [h6] using h
      omega
    · by_cases h7 : L=7
      · have h := hq.2.2.2.1 2 (by omega)
        have he : q 2=q 4 := by simpa only [h7] using h
        omega
      · by_cases h8 : L=8
        · have h := hq.2.2.2.1 3 (by omega)
          have he : q 3=q 4 := by simpa only [h8] using h
          omega
        · omega

/-- The canonical supplied predecessor/current rows are the original SAME
orbit rows. The exact equal width, complete normalized map and all R carry
ports remain in the conclusion; no positive-seed hypothesis is added. -/
theorem canonical_fourteen_nine_five_r_parents
    (n t : Nat) (ht : 1≤t) (r q : Nat → Nat) (N L a b : Nat)
    (hr : Canonical (orbit n (t-1)) r N) (hq : Canonical (orbit n t) q L)
    (hL : 5≤L) (hTail : TailCase a b)
    (hWord : columnSum q L 0=14 ∧ columnSum q L 1=9 ∧
      columnSum q L 2=5 ∧ columnSum q L 3=a ∧ columnSum q L 4=b) :
    9≤L ∧ N=L ∧ nextWidth (columnSum r N) N=L ∧
    (∀ i, i<L → nextColumns (columnSum r N) N i=columnSum q L i) ∧
    NongrowingProfile (columnSum r N) N a b := by
  have hTime : t-1+1=t := by omega
  have hqStep : Canonical (step (orbit n (t-1))) q L := by
    change Canonical (orbit n (t-1+1)) q L
    rw [hTime]
    exact hq
  have hra := NormalizationBridge.canonical_admissible (orbit n (t-1)) r N hr
  have hqa := NormalizationBridge.canonical_admissible (orbit n t) q L hq
  have hL9 := output_width_nine (columnSum q L) L a b hqa hL hTail hWord
  obtain ⟨d,hd,hRepresentation⟩ := representation_next (orbit n (t-1)) r
    (columnSum r N) N hr (fun _ _ => rfl)
  obtain ⟨hWidth,hSame⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step (orbit n (t-1))) d q (nextWidth (columnSum r N) N) L hd hqStep
  have hMap : ∀ i, i<L → nextColumns (columnSum r N) N i=columnSum q L i := by
    intro i hi
    have hiNext : i<nextWidth (columnSum r N) N := by rw [hWidth]; exact hi
    exact (hRepresentation i hiNext).symm.trans (hSame i hiNext)
  have hN8 : 8≤N := by
    unfold nextWidth at hWidth
    split at hWidth <;> omega
  have hOut : nextColumns (columnSum r N) N 0=14 ∧
      nextColumns (columnSum r N) N 1=9 ∧ nextColumns (columnSum r N) N 2=5 ∧
      nextColumns (columnSum r N) N 3=a ∧ nextColumns (columnSum r N) N 4=b := by
    simpa only [hMap 0 (by omega),hMap 1 (by omega),hMap 2 (by omega),
      hMap 3 (by omega),hMap 4 (by omega)] using hWord
  have hProfile := raw_fourteen_nine_five_r_profile (columnSum r N) N a b
    hra (by omega) hTail hOut
  have hEq : N=L := by
    simpa only [nextWidth,hProfile.1,if_pos] using hWidth
  exact ⟨hL9,hEq,hWidth,hMap,hProfile⟩

#print axioms raw_fourteen_nine_five_r_profile
#print axioms canonical_fourteen_nine_five_r_parents
end P196.Direct196Nongrowth.FourteenNineFiveQParents
