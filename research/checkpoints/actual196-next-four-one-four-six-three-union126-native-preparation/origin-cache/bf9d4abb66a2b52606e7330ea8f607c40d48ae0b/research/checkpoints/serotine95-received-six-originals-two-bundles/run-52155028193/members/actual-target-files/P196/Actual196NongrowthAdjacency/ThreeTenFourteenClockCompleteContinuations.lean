import P196.Foundations.LychrelDigitSums
import P196.Actual196NongrowthAdjacency.ThreeTenFourteenAcceptedContinuations

/-!
Focused finite-clock completion of the SAME selected310 continuation.
The only new numeric cases are clocks 5, 6 and 7. Four closed successor
equalities start from the accepted Foundation first_steps theorem at clock 3.
The canonical outer coefficient is transported using public decimal-width
uniqueness and value_injective. No accepted predecessor proof is reproduced.

The second endpoint retains the entire conditional consumer conclusion,
adds original k >= 10 for every a = 1 branch, and discharges only the
SixEightNine arm's former extra clock premise. All SAME rows, maps, cuts,
widths, bit alternatives and complete supplier conclusions remain literal.

Root95 supplied the focused finite-clock obligation and numeric hints.
R126 authored these new Lean proofs and the exact conclusion extension.
This source is uncompiled; no kernel/native acceptance is claimed.
-/

open DecimalDigits FoldedDecimal Lychrel196

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedVariables true

namespace P196.Actual196NongrowthAdjacency.ThreeTenFourteenClockCompleteContinuations

private def decimal_digit (n i : Nat) : Nat := (n / 10^i) % 10

private theorem decimal_digit_le (n i : Nat) : decimal_digit n i ≤ 9 := by
  have hmod : (n / 10^i) % 10 < 10 := Nat.mod_lt _ (by decide)
  dsimp only [decimal_digit]
  omega

private theorem canonical_52514 :
    Canonical 52514 (decimal_digit 52514) 5 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro i _hi
  exact decimal_digit_le 52514 i

private theorem canonical_94039 :
    Canonical 94039 (decimal_digit 94039) 5 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro i _hi
  exact decimal_digit_le 94039 i

private theorem canonical_187088 :
    Canonical 187088 (decimal_digit 187088) 6 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro i _hi
  exact decimal_digit_le 187088 i

private theorem orbit_five_six_seven :
    orbit 196 5 = 52514 ∧ orbit 196 6 = 94039 ∧ orbit 196 7 = 187088 := by
  have h3 : orbit 196 3 = 7436 := Lychrel196.first_steps.2.2
  have h4 : orbit 196 4 = 13783 := by
    change step (orbit 196 3) = 13783
    rw [h3]
    decide
  have h5 : orbit 196 5 = 52514 := by
    change step (orbit 196 4) = 52514
    rw [h4]
    decide
  have h6 : orbit 196 6 = 94039 := by
    change step (orbit 196 5) = 94039
    rw [h5]
    decide
  have h7 : orbit 196 7 = 187088 := by
    change step (orbit 196 6) = 187088
    rw [h6]
    decide
  exact ⟨h5,h6,h7⟩

private theorem canonical_outer_eq
    (n : Nat) (d e : Nat → Nat) (W L : Nat)
    (hd : Canonical n d W) (he : Canonical n e L) :
    columnSum d W 0 = columnSum e L 0 := by
  have hwidth : W = L :=
    (DecimalQuantitativeMass.decimalLength_of_canonical n d W hd).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical n e L he)
  subst W
  have hvalue : value d L = value e L :=
    hd.2.2.2.trans he.2.2.2.symm
  have hdigits := DecimalDigits.value_injective d e L hd.2.1 he.2.1 hvalue
  have hL : 0 < L := hd.1
  have hfirst : d 0 = e 0 := hdigits 0 hL
  have hlast : d (L-1) = e (L-1) := hdigits (L-1) (by omega)
  simp only [columnSum, reflected, Nat.sub_zero, hfirst, hlast]

theorem actual196_outer_six_impossible_at_five_six_seven
    (K W : Nat) (d : Nat → Nat)
    (hK : K = 5 ∨ K = 6 ∨ K = 7)
    (hcanon : Canonical (orbit 196 K) d W)
    (h0 : columnSum d W 0 = 6) : False := by
  obtain ⟨h5,h6,h7⟩ := orbit_five_six_seven
  rcases hK with rfl | rfl | rfl
  · have hc : Canonical 52514 d W := by simpa only [h5] using hcanon
    have houter := canonical_outer_eq 52514 d (decimal_digit 52514) W 5 hc canonical_52514
    have he : columnSum (decimal_digit 52514) 5 0 = 9 := by decide
    rw [he] at houter
    omega
  · have hc : Canonical 94039 d W := by simpa only [h6] using hcanon
    have houter := canonical_outer_eq 94039 d (decimal_digit 94039) W 5 hc canonical_94039
    have he : columnSum (decimal_digit 94039) 5 0 = 18 := by decide
    rw [he] at houter
    omega
  · have hc : Canonical 187088 d W := by simpa only [h7] using hcanon
    have houter := canonical_outer_eq 187088 d (decimal_digit 187088) W 6 hc canonical_187088
    have he : columnSum (decimal_digit 187088) 6 0 = 9 := by decide
    rw [he] at houter
    omega

theorem actual196_three_ten_fourteen_clock_complete_continuations
    (k W a : Nat) (d : Nat → Nat)
    (ha : a ≤ 1)
    (hcanon : Canonical (orbit 196 k) d W)
    (h0 : columnSum d W 0 = 3)
    (h1 : columnSum d W 1 = 10)
    (h2 : columnSum d W 2 = 14+2*a) :
    5 ≤ W ∧ 3 ≤ k ∧
    ∃ (r : Nat → Nat) (L u v t : Nat),
      4 ≤ L ∧ L+1 = W ∧
      Canonical (orbit 196 (k-1)) r L ∧
      Admissible L (columnSum r L) ∧
      nextWidth (columnSum r L) L = W ∧
      (∀ i : Nat, i < W →
        nextColumns (columnSum r L) L i = columnSum d W i) ∧
      carry (columnSum r L) L = 1 ∧
      u ≤ 1 ∧ v ≤ 1 ∧ t ≤ 1 ∧
      [columnSum r L 0,columnSum r L 1,columnSum r L 2] =
        [12,7+9*u,7+2*a+9*v] ∧
      [carry (columnSum r L) 0,carry (columnSum r L) 1,
       carry (columnSum r L) 2,carry (columnSum r L) 3] = [0,1,u,v] ∧
      [carry (columnSum r L) L,carry (columnSum r L) (L-1),
       carry (columnSum r L) (L-2),carry (columnSum r L) (L-3)] = [1,u,v,t] ∧
      a+u ≤ v+1 ∧
      (a = 1 → v = 0 → t = 0) ∧
      (L = 4 → a = 0 ∧ u = v ∧ t = 1) ∧
      (L = 5 → v = 1 ∧ t = u) ∧
      (L = 6 → t = v) ∧
      (a = 1 →
        v = u ∧ 7 ≤ W ∧ 7 ≤ k ∧ 10 ≤ k ∧
        ∃ (s : Nat → Nat) (M e : Nat),
          Canonical (orbit 196 (k-2)) s M ∧
          Admissible M (columnSum s M) ∧ 4 ≤ M ∧
          nextWidth (columnSum s M) M = L ∧
          (∀ i : Nat, i < L →
            nextColumns (columnSum s M) M i = columnSum r L i) ∧
          carry (columnSum s M) M = 0 ∧ M = L ∧
          e ≤ 1 ∧ u+e ≤ 1 ∧
          [columnSum s M 0,columnSum s M 1,columnSum s M 2] =
            [6,3+5*u,9+5*e] ∧
          [carry (columnSum s M) 0,carry (columnSum s M) 1,
           carry (columnSum s M) 2,carry (columnSum s M) 3] = [0,0,0,e] ∧
          [carry (columnSum s M) M,carry (columnSum s M) (M-1),
           carry (columnSum s M) (M-2),carry (columnSum s M) (M-3)] =
            [0,0,1-u,1-u] ∧
          ((u = 0 ∧ e = 0) ∨ (u = 0 ∧ e = 1) ∨ (u = 1 ∧ e = 0)) ∧
          (u = 0 → e = 0 →
    6 ≤ M ∧
    ∃ p9 q9 r9 s9 : Nat → Nat, ∃ N9 b9 c9 h9 : Nat,
      5 ≤ N9 ∧ N9+1 = M ∧ b9 ≤ 1 ∧ c9 ≤ 1 ∧ h9 ≤ 1 ∧
      Canonical (orbit 196 (k-3)) p9 M ∧
      Admissible M (columnSum p9 M) ∧
      nextWidth (columnSum p9 M) M = M ∧
      (∀ i : Nat, i < M →
        nextColumns (columnSum p9 M) M i = columnSum s M i) ∧
      carry (columnSum p9 M) M = 0 ∧
      [(columnSum p9 M) 0,(columnSum p9 M) 1,(columnSum p9 M) 2] = [3,1,9+5*b9] ∧
      [carry (columnSum p9 M) 0,carry (columnSum p9 M) 1,
       carry (columnSum p9 M) 2,carry (columnSum p9 M) 3] = [0,0,0,b9] ∧
      [carry (columnSum p9 M) M,carry (columnSum p9 M) (M-1),
       carry (columnSum p9 M) (M-2),carry (columnSum p9 M) (M-3)] = [0,0,1,1] ∧
      Canonical (orbit 196 (k-4)) q9 M ∧
      Admissible M (columnSum q9 M) ∧
      nextWidth (columnSum q9 M) M = M ∧
      (∀ i : Nat, i < M →
        nextColumns (columnSum q9 M) M i = columnSum p9 M i) ∧
      carry (columnSum q9 M) M = 0 ∧
      [(columnSum q9 M) 0,(columnSum q9 M) 1,(columnSum q9 M) 2] = [1,10,14+2*b9] ∧
      [carry (columnSum q9 M) 0,carry (columnSum q9 M) 1,
       carry (columnSum q9 M) 2,carry (columnSum q9 M) 3] = [0,0,1,1] ∧
      [carry (columnSum q9 M) M,carry (columnSum q9 M) (M-1),
       carry (columnSum q9 M) (M-2),carry (columnSum q9 M) (M-3)] = [0,1,1,b9] ∧
      Canonical (orbit 196 (k-5)) r9 N9 ∧
      Admissible N9 (columnSum r9 N9) ∧
      nextWidth (columnSum r9 N9) N9 = M ∧
      (∀ i : Nat, i < M →
        nextColumns (columnSum r9 N9) N9 i = columnSum q9 M i) ∧
      carry (columnSum r9 N9) N9 = 1 ∧
      [(columnSum r9 N9) 0,(columnSum r9 N9) 1,(columnSum r9 N9) 2] = [10,18,5+2*b9+9*c9] ∧
      [carry (columnSum r9 N9) 0,carry (columnSum r9 N9) 1,
       carry (columnSum r9 N9) 2,carry (columnSum r9 N9) 3] = [0,1,1,c9] ∧
      [carry (columnSum r9 N9) N9,carry (columnSum r9 N9) (N9-1),
       carry (columnSum r9 N9) (N9-2),carry (columnSum r9 N9) (N9-3)] = [1,1,c9,h9] ∧
      Canonical (orbit 196 (k-6)) s9 N9 ∧
      Admissible N9 (columnSum s9 N9) ∧
      nextWidth (columnSum s9 N9) N9 = N9 ∧
      (∀ i : Nat, i < N9 →
        nextColumns (columnSum s9 N9) N9 i = columnSum r9 N9 i) ∧
      carry (columnSum s9 N9) N9 = 0 ∧
      [(columnSum s9 N9) 0,(columnSum s9 N9) 1,(columnSum s9 N9) 2] = [5,9,2+b9+5*c9] ∧
      [carry (columnSum s9 N9) 0,carry (columnSum s9 N9) 1,
       carry (columnSum s9 N9) 2,carry (columnSum s9 N9) 3] = [0,0,0,0] ∧
      [carry (columnSum s9 N9) N9,carry (columnSum s9 N9) (N9-1),
       carry (columnSum s9 N9) (N9-2),carry (columnSum s9 N9) (N9-3)] = [0,0,0,1-c9]) ∧
          (u = 0 → e = 1 →
            8 ≤ W ∧
    7 ≤ M ∧ ∃ p14 q14 r14 s14 : Nat → Nat, ∃ h14 : Nat, h14 ≤ 1 ∧
        Canonical (orbit 196 (k-3)) p14 M ∧
        Admissible M (columnSum p14 M) ∧
        carry (columnSum p14 M) M = 0 ∧
        nextWidth (columnSum p14 M) M = M ∧
        (∀ i : Nat, i < M →
          nextColumns (columnSum p14 M) M i = columnSum s M i) ∧
        [(columnSum p14 M) 0,(columnSum p14 M) 1,(columnSum p14 M) 2] = [3,1,17] ∧
        [carry (columnSum p14 M) 0,carry (columnSum p14 M) 1,carry (columnSum p14 M) 2,carry (columnSum p14 M) 3] = [0,0,0,1] ∧
        [carry (columnSum p14 M) M,carry (columnSum p14 M) (M-1),carry (columnSum p14 M) (M-2),carry (columnSum p14 M) (M-3)] = [0,0,1,0] ∧
        Canonical (orbit 196 (k-4)) q14 M ∧
        Admissible M (columnSum q14 M) ∧
        carry (columnSum q14 M) M = 0 ∧
        nextWidth (columnSum q14 M) M = M ∧
        (∀ i : Nat, i < M →
          nextColumns (columnSum q14 M) M i = columnSum p14 M i) ∧
        [(columnSum q14 M) 0,(columnSum q14 M) 1,(columnSum q14 M) 2] = [1,10,18] ∧
        [carry (columnSum q14 M) 0,carry (columnSum q14 M) 1,carry (columnSum q14 M) 2,carry (columnSum q14 M) 3] = [0,0,1,1] ∧
        [carry (columnSum q14 M) M,carry (columnSum q14 M) (M-1),carry (columnSum q14 M) (M-2),carry (columnSum q14 M) (M-3)] = [0,1,1,0] ∧
        Canonical (orbit 196 (k-5)) r14 (M-1) ∧
        Admissible (M-1) (columnSum r14 (M-1)) ∧
        carry (columnSum r14 (M-1)) (M-1) = 1 ∧
        nextWidth (columnSum r14 (M-1)) (M-1) = M ∧
        (∀ i : Nat, i < M →
          nextColumns (columnSum r14 (M-1)) (M-1) i = columnSum q14 M i) ∧
        [(columnSum r14 (M-1)) 0,(columnSum r14 (M-1)) 1,(columnSum r14 (M-1)) 2] = [10,18,18] ∧
        [carry (columnSum r14 (M-1)) 0,carry (columnSum r14 (M-1)) 1,carry (columnSum r14 (M-1)) 2,carry (columnSum r14 (M-1)) 3] = [0,1,1,1] ∧
        [carry (columnSum r14 (M-1)) (M-1),carry (columnSum r14 (M-1)) ((M-1)-1),carry (columnSum r14 (M-1)) ((M-1)-2),carry (columnSum r14 (M-1)) ((M-1)-3)] = [1,1,1,h14] ∧
        Canonical (orbit 196 (k-6)) s14 (M-1) ∧
        Admissible (M-1) (columnSum s14 (M-1)) ∧
        carry (columnSum s14 (M-1)) (M-1) = 0 ∧
        nextWidth (columnSum s14 (M-1)) (M-1) = (M-1) ∧
        (∀ i : Nat, i < (M-1) →
          nextColumns (columnSum s14 (M-1)) (M-1) i = columnSum r14 (M-1) i) ∧
        [(columnSum s14 (M-1)) 0,(columnSum s14 (M-1)) 1,(columnSum s14 (M-1)) 2] = [5,9,9] ∧
        [carry (columnSum s14 (M-1)) 0,carry (columnSum s14 (M-1)) 1,carry (columnSum s14 (M-1)) 2,carry (columnSum s14 (M-1)) 3] = [0,0,0,0] ∧
        [carry (columnSum s14 (M-1)) (M-1),carry (columnSum s14 (M-1)) ((M-1)-1),carry (columnSum s14 (M-1)) ((M-1)-2),carry (columnSum s14 (M-1)) ((M-1)-3)] = [0,0,0,0]) ∧
          (u = 1 →
    ∃ r8 : Nat → Nat, ∃ N8 b8 c8 h8 : Nat,
      Canonical (orbit 196 (k-3)) r8 N8 ∧ Admissible N8 (columnSum r8 N8) ∧
      5 ≤ N8 ∧ carry (columnSum r8 N8) N8 = 1 ∧ N8+1 = M ∧
      nextWidth (columnSum r8 N8) N8 = M ∧
      (∀ i : Nat, i < M →
        nextColumns (columnSum r8 N8) N8 i = columnSum s M i) ∧
      b8 ≤ 1 ∧ c8 ≤ 1 ∧ h8 ≤ 1 ∧
      [columnSum r8 N8 0,columnSum r8 N8 1,columnSum r8 N8 2] = [15,2+9*b8,7+9*c8] ∧
      [carry (columnSum r8 N8) 0,carry (columnSum r8 N8) 1,
       carry (columnSum r8 N8) 2,carry (columnSum r8 N8) 3] = [0,1,b8,c8] ∧
      [carry (columnSum r8 N8) N8,carry (columnSum r8 N8) (N8-1),
       carry (columnSum r8 N8) (N8-2),carry (columnSum r8 N8) (N8-3)] = [1,b8,c8,h8])) := by
  obtain ⟨hW5,hk3,r,L,u,v,t,hL4,hLW,hcanR,hadmR,hnextR,hjoinR,
    hgrowR,hu,hv,ht,hprefixR,hlowR,hhighR,hcorr,hforced,hcorner4,
    hcorner5,hcorner6,hselected⟩ :=
    ThreeTenFourteenAcceptedContinuations.actual196_three_ten_fourteen_accepted_continuations
      k W a d ha hcanon h0 h1 h2
  refine ⟨hW5,hk3,r,L,u,v,t,hL4,hLW,hcanR,hadmR,hnextR,hjoinR,
    hgrowR,hu,hv,ht,hprefixR,hlowR,hhighR,hcorr,hforced,hcorner4,
    hcorner5,hcorner6,?_⟩
  intro ha1
  obtain ⟨hvu,hW7,hk7,s,M,e,hcanS,hadmS,hM4,hnextS,hjoinS,
    hngS,hML,he,hue,hprefixS,hlowS,hhighS,hcases,h9,h14,h8⟩ := hselected ha1
  have hs0 : columnSum s M 0 = 6 := by
    have hp := hprefixS
    simp only [List.cons.injEq, and_true] at hp
    exact hp.1
  have hk10 : 10 ≤ k := by
    apply Decidable.byContradiction
    intro hnot
    have hK : k-2 = 5 ∨ k-2 = 6 ∨ k-2 = 7 := by omega
    exact actual196_outer_six_impossible_at_five_six_seven (k-2) M s hK hcanS hs0
  exact ⟨hvu,hW7,hk7,hk10,s,M,e,hcanS,hadmS,hM4,hnextS,hjoinS,
    hngS,hML,he,hue,hprefixS,hlowS,hhighS,hcases,h9,h14,fun hu1 => h8 hu1 hk10⟩

#print axioms actual196_outer_six_impossible_at_five_six_seven
#print axioms actual196_three_ten_fourteen_clock_complete_continuations

end P196.Actual196NongrowthAdjacency.ThreeTenFourteenClockCompleteContinuations
