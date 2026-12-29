import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-! Complete SAME-source predecessor profile for the [7,4,12] output.
Short widths use the accepted original prefix API. No inverse search runs. -/
namespace P196.Direct196Nongrowth.SevenFourTwelveRParents
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization DecimalZeroGap
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

def SourceProfile (s : Nat → Nat) (N : Nat) : Prop :=
  carry s N=0 ∧ s 0=3 ∧ s 1=12 ∧ s 2=5 ∧
  carry s 0=0 ∧ carry s 1=0 ∧ carry s 2=1 ∧ carry s 3=0 ∧
  backCarry s N 0=0 ∧ backCarry s N 1=1 ∧
  backCarry s N 2=0 ∧ backCarry s N 3=1

private theorem fringe_carries (s : Nat → Nat) (N i : Nat)
    (hs : Admissible N s) (hi : i<N) :
    carry s (i+1)=(s i+carry s i)/10 ∧
    backCarry s N i=(s i+backCarry s N (i+1))/10 := by
  have hIndex : N-1-i=N-(i+1) := by omega
  simpa only [backCarry,hIndex] using
    folded_carry_transition s N i hi hs.2.2.2.1

private theorem nongrowing_equation (s : Nat → Nat) (N i : Nat)
    (hs : Admissible N s) (hi : i<N) (hZero : carry s N=0) :
    nextColumns s N i+10*(carry s (i+1)+backCarry s N i)=
      2*s i+carry s i+backCarry s N (i+1) := by
  have hIndex : N-1-i=N-(i+1) := by omega
  simpa only [backCarry,hIndex] using
    next_column_no_overflow s N i hi hs.2.2.2.1 hZero

private theorem growing_equation (s : Nat → Nat) (N i : Nat)
    (hs : Admissible N s) (hi0 : 0<i) (hi : i<N) (hGrow : carry s N=1) :
    nextColumns s N i+10*(carry s (i+1)+backCarry s N (i-1))=
      s i+s (i-1)+carry s i+backCarry s N i := by
  have hIndex : N-(i-1)=N-i+1 := by omega
  simpa only [backCarry,hIndex] using
    next_column_overflow_interior s N i hi0 hi hs.2.2.2.1 hGrow

private theorem scalar_growing_zero (x c d : Nat)
    (_hx : x≤18) (_hc : c≤1) (_hd : d≤1)
    (_he : 7+10*c=x+1) (_hr : 1=(x+d)/10) :
    x=16 ∧ c=1 := by omega

private theorem scalar_growing_one_false (x c d : Nat)
    (_hx : x≤18) (_hc : c≤1) (_hd : d≤1)
    (_he : 4+10*(c+1)=x+16+1+d) (_hl : c=(x+1)/10) : False := by omega

private theorem scalar_zero (x c d : Nat) (_hx : x≤18)
    (_hc : c≤1) (_hd : d≤1) (_he : 7+10*c=2*x+d)
    (_hl : c=x/10) (_hr : 0=(x+d)/10) :
    x=3 ∧ c=0 ∧ d=1 := by omega

private theorem scalar_one (x c d : Nat) (_hx : x≤18)
    (_hc : c≤1) (_hd : d≤1) (_he : 4+10*(c+1)=2*x+d)
    (_hl : c=x/10) (_hr : 1=(x+d)/10) :
    x=12 ∧ c=1 ∧ d=0 := by omega

private theorem scalar_two (x c d : Nat) (_hx : x≤18)
    (_hc : c≤1) (_hd : d≤1) (_he : 12+10*c=2*x+1+d)
    (_hl : c=(x+1)/10) (_hr : 0=(x+d)/10) :
    x=5 ∧ c=0 ∧ d=1 := by omega

/-- Both modes are covered; the growing mode is proved impossible. -/
theorem raw_seven_four_twelve_source_profile (s : Nat → Nat) (N : Nat)
    (hs : Admissible N s)
    (hPrefix : DecimalPrefixObstruction.Prefix
      (nextColumns s N) (nextWidth s N) 7 4 12) :
    4≤N ∧ SourceProfile s N := by
  have hN := DecimalPrefixObstruction.input_width_ge_four s N 7 4 12
    hs hPrefix (by decide) (by decide)
  obtain ⟨_,h0,h1,h2⟩ := hPrefix
  have hi (i : Nat) (h : i<3) : i<N := by omega
  have hsB (i : Nat) (h : i<3) : s i≤18 := hs.2.2.1 i (hi i h)
  have hcB (i : Nat) (h : i≤3) : carry s i≤1 :=
    carry_bounded s N hs.2.2.1 i (by omega)
  have hbB (i : Nat) : backCarry s N i≤1 := backCarry_bounded s N i hs.2.2.1
  have hc0 : carry s 0=0 := rfl
  have hr0 := fringe_carries s N 0 hs (hi 0 (by decide))
  have hr1 := fringe_carries s N 1 hs (hi 1 (by decide))
  have hr2 := fringe_carries s N 2 hs (hi 2 (by decide))
  have hZero : carry s N=0 := by
    by_cases hZero : carry s N=0
    · exact hZero
    · have hBit := carry_bounded s N hs.2.2.1 N (Nat.le_refl N)
      have hGrow : carry s N=1 := by omega
      have hb0 : backCarry s N 0=1 := by
        simpa only [backCarry,Nat.sub_zero] using hGrow
      have e0 := next_column_overflow_outer s N hs.1 hGrow
      have e1 := growing_equation s N 1 hs (by decide) (hi 1 (by decide)) hGrow
      simp only [h0,hb0,hc0,Nat.add_zero,Nat.zero_add] at e0 hr0
      obtain ⟨s0,c1⟩ := scalar_growing_zero (s 0) (carry s 1) (backCarry s N 1)
        (hsB 0 (by decide)) (hcB 1 (by decide)) (hbB 1) e0 hr0.2
      simp only [h1,s0,c1,hb0,Nat.add_zero,Nat.zero_add] at e1 hr1
      exact False.elim (scalar_growing_one_false (s 1) (carry s 2)
        (backCarry s N 1) (hsB 1 (by decide)) (hcB 2 (by decide)) (hbB 1) e1 hr1.1)
  have hb0 : backCarry s N 0=0 := by
    simpa only [backCarry,Nat.sub_zero] using hZero
  have e0 := nongrowing_equation s N 0 hs (hi 0 (by decide)) hZero
  have e1 := nongrowing_equation s N 1 hs (hi 1 (by decide)) hZero
  have e2 := nongrowing_equation s N 2 hs (hi 2 (by decide)) hZero
  simp only [h0,hb0,hc0,Nat.add_zero,Nat.zero_add] at e0 hr0
  obtain ⟨s0,c1,b1⟩ := scalar_zero (s 0) (carry s 1) (backCarry s N 1)
    (hsB 0 (by decide)) (hcB 1 (by decide)) (hbB 1) e0 hr0.1 hr0.2
  simp only [h1,c1,b1,Nat.add_zero] at e1 hr1
  obtain ⟨s1,c2,b2⟩ := scalar_one (s 1) (carry s 2) (backCarry s N 2)
    (hsB 1 (by decide)) (hcB 2 (by decide)) (hbB 2) e1 hr1.1 hr1.2
  simp only [h2,c2,b2,Nat.add_zero] at e2 hr2
  obtain ⟨s2,c3,b3⟩ := scalar_two (s 2) (carry s 3) (backCarry s N 3)
    (hsB 2 (by decide)) (hcB 3 (by decide)) (hbB 3) e2 hr2.1 hr2.2
  exact ⟨hN,hZero,s0,s1,s2,hc0,c1,c2,c3,hb0,b1,b2,b3⟩

/-- Exact SAME supplied S(t-1),R(t), full normalized map, and all source ports. -/
theorem canonical_seven_four_twelve_s_parents
    (n t : Nat) (ht : 1≤t) (s r : Nat → Nat) (N L : Nat)
    (hs : Canonical (orbit n (t-1)) s N) (hr : Canonical (orbit n t) r L)
    (hL : 3≤L)
    (hWord : columnSum r L 0=7 ∧ columnSum r L 1=4 ∧ columnSum r L 2=12) :
    5≤L ∧ N=L ∧ nextWidth (columnSum s N) N=L ∧
    (∀ i, i<L → nextColumns (columnSum s N) N i=columnSum r L i) ∧
    SourceProfile (columnSum s N) N := by
  have hTime : t-1+1=t := by omega
  have hrStep : Canonical (step (orbit n (t-1))) r L := by
    change Canonical (orbit n (t-1+1)) r L
    rw [hTime]
    exact hr
  have hsa := NormalizationBridge.canonical_admissible (orbit n (t-1)) s N hs
  have hra := NormalizationBridge.canonical_admissible (orbit n t) r L hr
  have hCurrent : DecimalPrefixObstruction.Prefix (columnSum r L) L 7 4 12 := ⟨hL,hWord⟩
  have hL5 := DecimalPrefixObstruction.prefix_width_ge_five (columnSum r L) L
    7 4 12 hra hCurrent (by decide) (by decide)
  obtain ⟨d,hd,hRepresentation⟩ := representation_next (orbit n (t-1)) s
    (columnSum s N) N hs (fun _ _ => rfl)
  obtain ⟨hWidth,hSame⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step (orbit n (t-1))) d r (nextWidth (columnSum s N) N) L hd hrStep
  have hMap : ∀ i, i<L → nextColumns (columnSum s N) N i=columnSum r L i := by
    intro i hi
    have hiNext : i<nextWidth (columnSum s N) N := by rw [hWidth]; exact hi
    exact (hRepresentation i hiNext).symm.trans (hSame i hiNext)
  have hNextPrefix : DecimalPrefixObstruction.Prefix
      (nextColumns (columnSum s N) N) (nextWidth (columnSum s N) N) 7 4 12 := by
    exact ⟨by omega,
      (hMap 0 (by omega)).trans hWord.1,
      (hMap 1 (by omega)).trans hWord.2.1,
      (hMap 2 (by omega)).trans hWord.2.2⟩
  obtain ⟨_,hProfile⟩ := raw_seven_four_twelve_source_profile (columnSum s N) N
    hsa hNextPrefix
  have hEq : N=L := by
    simpa only [nextWidth,hProfile.1,if_pos] using hWidth
  exact ⟨hL5,hEq,hWidth,hMap,hProfile⟩

#print axioms SourceProfile
#print axioms raw_seven_four_twelve_source_profile
#print axioms canonical_seven_four_twelve_s_parents
end P196.Direct196Nongrowth.SevenFourTwelveRParents
