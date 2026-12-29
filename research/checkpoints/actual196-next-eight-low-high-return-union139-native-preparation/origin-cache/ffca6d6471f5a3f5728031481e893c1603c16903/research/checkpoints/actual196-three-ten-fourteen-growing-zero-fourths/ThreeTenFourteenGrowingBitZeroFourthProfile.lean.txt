import P196.Foundations.LychrelDigitSums
import P196.Actual196NongrowthAdjacency.ThreeTenFourteenFiveNineGrowthRefinement

/-!
SOURCE_ONLY_UNCOMPILED.

This extends only the retained b7=0 growing arm of the SAME actual
ThreeTenFourteen history. Every previous field is retained literally.
The added conclusion forces h7=0 and bounds the fourth columns of its
same p7, r7 and s14 witnesses. No occurrence or global exclusion is asserted.

The accepted Foundation is reused. The exact full-parent supplier is
source-reviewed but native pending. The generic helper uses only its
existing carry equations, admissibility and three supplied column joins.
-/

namespace P196.Actual196NongrowthAdjacency.ThreeTenFourteenGrowingBitZeroFourthProfile

open DecimalDigits FoldedDecimal Lychrel196

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem same_growing_bit_zero_fourths
    (N S : Nat) (q p r s : Nat → Nat) (j h : Nat)
    (hN : 6 ≤ N) (hNS : N+1 = S)
    (haQ : Admissible (N-1) q) (haP : Admissible N p)
    (haR : Admissible N r) (haS : Admissible S s)
    (hgQ : carry q (N-1) = 1) (hngP : carry p N = 0)
    (hgR : carry r N = 1) (hj : j ≤ 1)
    (hq2 : q 2 = 2) (hr2 : r 2 = 5)
    (hql3 : carry q 3 = 0) (hqh3 : carry q ((N-1)-3) = j)
    (hpl3 : carry p 3 = 1) (hph3 : carry p (N-3) = 1)
    (hrl3 : carry r 3 = 0) (hrh3 : carry r (N-3) = h)
    (hsh3 : carry s (S-3) = 0)
    (hQP : nextColumns q (N-1) 3 = p 3)
    (hPR : nextColumns p N 3 = r 3)
    (hRS : nextColumns r N 3 = s 3) :
    h = 0 ∧ 9 ≤ p 3 ∧ p 3 ≤ 11 ∧ r 3 ≤ 4 ∧
      5 ≤ s 3 ∧ s 3 ≤ 9 := by
  have hindexQ : (N-1)-1-2 = (N-1)-3 := by omega
  have hindexP : N-1-3 = N-4 := by omega
  have hindexR : N-1-2 = N-3 := by omega
  have hdelayQ := folded_delay_update q (N-1) 2 (by omega) haQ.2.2.2.1
  simp only [Nat.reduceAdd, hindexQ, hq2, hqh3] at hdelayQ
  have hjmod : (2+j)%10 = 2+j := Nat.mod_eq_of_lt (by omega)
  rw [hjmod] at hdelayQ
  have hemitQ := folded_emission_overflow q (N-1) 3 (by omega) hgQ
  rw [hdelayQ, hql3, hQP] at hemitQ
  simp only [Nat.add_zero] at hemitQ
  have hqmod := Nat.mod_lt (q 3) (by decide : 0 < 10)
  have hpUpper : p 3 ≤ 12 := by omega
  have hph4 := carry_bounded p N haP.2.2.1 (N-4) (Nat.sub_le N 4)
  obtain ⟨hpl4,hph⟩ :=
    folded_carry_transition p N 3 (by omega) haP.2.2.2.1
  simp only [Nat.reduceAdd, hindexP, hpl3, hph3] at hpl4 hph
  have hpLower : 9 ≤ p 3 := by omega
  have hpl4one : carry p 4 = 1 := by omega
  have hemitP := next_column_no_overflow p N 3 (by omega) haP.2.2.2.1 hngP
  rw [hPR] at hemitP
  simp only [Nat.reduceAdd, hindexP, hpl3, hph3, hpl4one,
    Nat.reduceMul] at hemitP
  have hrUpper : r 3 ≤ 6 := by omega
  have hrh4 := carry_bounded r N haR.2.2.1 (N-4) (Nat.sub_le N 4)
  have hrh := (folded_carry_transition r N 3 (by omega) haR.2.2.2.1).2
  simp only [hindexP, hrh3] at hrh
  have hzero : h = 0 := by omega
  have hdelayR := folded_delay_update r N 2 (by omega) haR.2.2.2.1
  simp only [Nat.reduceAdd, hindexR, hr2, hrh3, hzero,
    Nat.add_zero, Nat.reduceMod] at hdelayR
  have hemitR := folded_emission_overflow r N 3 (by omega) hgR
  rw [hdelayR, hrl3, hRS] at hemitR
  simp only [Nat.add_zero] at hemitR
  have hrmod : r 3 % 10 = r 3 := Nat.mod_eq_of_lt (by omega)
  rw [hrmod] at hemitR
  have hsh := (folded_carry_transition s S 3 (by omega) haS.2.2.2.1).2
  rw [hsh3] at hsh
  have hsUpper : s 3 ≤ 9 := by omega
  refine ⟨hzero,hpLower,?_,?_,?_,hsUpper⟩ <;> omega

theorem actual196_three_ten_fourteen_growing_bit_zero_fourths
    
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
       carry (columnSum s9 N9) (N9-2),carry (columnSum s9 N9) (N9-3)] = [0,0,0,1-c9] ∧
      (b9 = 0 → c9 = 0 →
    ∃ r7 : Nat → Nat, ∃ N7 : Nat,
      Canonical (orbit 196 (k-7)) r7 N7 ∧
      Admissible N7 (columnSum r7 N7) ∧ 5 ≤ N7 ∧
      carry (columnSum r7 N7) N7 = 0 ∧ N7 = N9 ∧
      nextWidth (columnSum r7 N7) N7 = N9 ∧
      (∀ i : Nat, i < N9 → nextColumns (columnSum r7 N7) N7 i = columnSum s9 N9 i) ∧
      ∃ a7 : Nat, a7 ≤ 1 ∧
        [columnSum r7 N7 0,columnSum r7 N7 1,columnSum r7 N7 2] = [2,9+5*a7,11-a7] ∧
        [carry (columnSum r7 N7) 0,carry (columnSum r7 N7) 1,
         carry (columnSum r7 N7) 2,carry (columnSum r7 N7) 3] = [0,0,a7,1] ∧
        [carry (columnSum r7 N7) N7,carry (columnSum r7 N7) (N7-1),
         carry (columnSum r7 N7) (N7-2),carry (columnSum r7 N7) (N7-3)] = [0,1,1,a7]) ∧
      (b9 = 1 → c9 = 0 →
    ∃ r7 : Nat → Nat, ∃ N7 : Nat,
      Canonical (orbit 196 (k-7)) r7 N7 ∧
      Admissible N7 (columnSum r7 N7) ∧ 4 ≤ N7 ∧
      nextWidth (columnSum r7 N7) N7 = N9 ∧
      (∀ i : Nat, i < N9 → nextColumns (columnSum r7 N7) N7 i = columnSum s9 N9 i) ∧
      ((carry (columnSum r7 N7) N7 = 0 ∧ N7 = N9 ∧ 5 ≤ N7 ∧
        ∃ a7 : Nat, a7 ≤ 1 ∧
          [columnSum r7 N7 0,columnSum r7 N7 1,columnSum r7 N7 2] = [2,9+5*a7,11] ∧
          [carry (columnSum r7 N7) 0,carry (columnSum r7 N7) 1,
           carry (columnSum r7 N7) 2,carry (columnSum r7 N7) 3] = [0,0,a7,1] ∧
          [carry (columnSum r7 N7) N7,carry (columnSum r7 N7) (N7-1),
           carry (columnSum r7 N7) (N7-2),carry (columnSum r7 N7) (N7-3)] = [0,1,1,1-a7]) ∨
       (carry (columnSum r7 N7) N7 = 1 ∧ N7+1 = N9 ∧ 5 ≤ N7 ∧
          [columnSum r7 N7 0,columnSum r7 N7 1,columnSum r7 N7 2] = [14,13,9] ∧
          [carry (columnSum r7 N7) 0,carry (columnSum r7 N7) 1,
           carry (columnSum r7 N7) 2,carry (columnSum r7 N7) 3] = [0,1,1,1] ∧
          [carry (columnSum r7 N7) N7,carry (columnSum r7 N7) (N7-1),
           carry (columnSum r7 N7) (N7-2),carry (columnSum r7 N7) (N7-3)] = [1,1,0,0]))) ∧
      (b9 = 0 → c9 = 1 →
        8 ≤ W ∧
    6 ≤ N9 ∧ ∃ r7 : Nat → Nat, ∃ N7 : Nat,
      Canonical (orbit 196 (k-7)) r7 N7 ∧
      Admissible N7 (columnSum r7 N7) ∧ 4 ≤ N7 ∧
      nextWidth (columnSum r7 N7) N7 = N9 ∧
      (∀ i : Nat, i < N9 → nextColumns (columnSum r7 N7) N7 i = columnSum s9 N9 i) ∧
      ((carry (columnSum r7 N7) N7 = 0 ∧ N7 = N9 ∧ 6 ≤ N7 ∧
        ∃ a7 : Nat, a7 ≤ 1 ∧
          [columnSum r7 N7 0,columnSum r7 N7 1,columnSum r7 N7 2] = [2,9+5*a7,13] ∧
          [carry (columnSum r7 N7) 0,carry (columnSum r7 N7) 1,
           carry (columnSum r7 N7) 2,carry (columnSum r7 N7) 3] = [0,0,a7,1] ∧
          [carry (columnSum r7 N7) N7,carry (columnSum r7 N7) (N7-1),
           carry (columnSum r7 N7) (N7-2),carry (columnSum r7 N7) (N7-3)] = [0,1,1,1-a7]) ∨
       (carry (columnSum r7 N7) N7 = 1 ∧ N7+1 = N9 ∧ 5 ≤ N7 ∧
        ∃ a7 b7 h7 : Nat, a7 ≤ 1 ∧ b7 ≤ 1 ∧ h7 ≤ 1 ∧
          [columnSum r7 N7 0,columnSum r7 N7 1,columnSum r7 N7 2] = [14,4+9*a7,3+9*b7] ∧
          [carry (columnSum r7 N7) 0,carry (columnSum r7 N7) 1,
           carry (columnSum r7 N7) 2,carry (columnSum r7 N7) 3] = [0,1,a7,b7] ∧
          [carry (columnSum r7 N7) N7,carry (columnSum r7 N7) (N7-1),
           carry (columnSum r7 N7) (N7-2),carry (columnSum r7 N7) (N7-3)] = [1,a7,b7,h7] ∧
          (N7 = 5 → b7 = 1 ∧ h7 = a7)))) ∧
      (b9 = 1 → c9 = 1 →
    ∃ r7 : Nat → Nat, ∃ N7 : Nat,
      Canonical (orbit 196 (k-7)) r7 N7 ∧
      Admissible N7 (columnSum r7 N7) ∧ 4 ≤ N7 ∧
      nextWidth (columnSum r7 N7) N7 = N9 ∧
      (∀ i : Nat, i < N9 → nextColumns (columnSum r7 N7) N7 i = columnSum s9 N9 i) ∧
      ((carry (columnSum r7 N7) N7 = 0 ∧ N7 = N9 ∧ 5 ≤ N7 ∧
        ∃ a7 : Nat, a7 ≤ 1 ∧
          [columnSum r7 N7 0,columnSum r7 N7 1,columnSum r7 N7 2] = [2,9+5*a7,14-a7] ∧
          [carry (columnSum r7 N7) 0,carry (columnSum r7 N7) 1,
           carry (columnSum r7 N7) 2,carry (columnSum r7 N7) 3] = [0,0,a7,1] ∧
          [carry (columnSum r7 N7) N7,carry (columnSum r7 N7) (N7-1),
           carry (columnSum r7 N7) (N7-2),carry (columnSum r7 N7) (N7-3)] = [0,1,1,a7] ∧
          (N7 = 5 → a7 = 0)) ∨
       (carry (columnSum r7 N7) N7 = 1 ∧ N7+1 = N9 ∧
        ∃ a7 b7 h7 : Nat, a7 ≤ 1 ∧ b7 ≤ 1 ∧ h7 ≤ 1 ∧
          [columnSum r7 N7 0,columnSum r7 N7 1,columnSum r7 N7 2] = [14,4+9*a7,4+9*b7] ∧
          [carry (columnSum r7 N7) 0,carry (columnSum r7 N7) 1,
           carry (columnSum r7 N7) 2,carry (columnSum r7 N7) 3] = [0,1,a7,b7] ∧
          [carry (columnSum r7 N7) N7,carry (columnSum r7 N7) (N7-1),
           carry (columnSum r7 N7) (N7-2),carry (columnSum r7 N7) (N7-3)] = [1,a7,b7,h7] ∧
          (N7 = 4 → a7 = b7 ∧ h7 = 1) ∧
          (N7 = 5 → b7 = 0 ∧ h7 = a7))))) ∧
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
        [carry (columnSum s14 (M-1)) (M-1),carry (columnSum s14 (M-1)) ((M-1)-1),carry (columnSum s14 (M-1)) ((M-1)-2),carry (columnSum s14 (M-1)) ((M-1)-3)] = [0,0,0,0] ∧
    ∃ r7 : Nat → Nat, ∃ N7 : Nat,
      Canonical (orbit 196 (k-7)) r7 N7 ∧
      Admissible N7 (columnSum r7 N7) ∧ 4 ≤ N7 ∧
      nextWidth (columnSum r7 N7) N7 = (M-1) ∧
      (∀ i : Nat, i < (M-1) → nextColumns (columnSum r7 N7) N7 i = columnSum s14 (M-1) i) ∧
      ((carry (columnSum r7 N7) N7 = 0 ∧ N7 = (M-1) ∧
        ∃ a7 b7 : Nat, a7 ≤ 1 ∧ b7 ≤ 1 ∧ a7 ≤ b7 ∧
          [columnSum r7 N7 0,columnSum r7 N7 1,columnSum r7 N7 2] = [2,9+5*a7,9+5*b7] ∧
          [carry (columnSum r7 N7) 0,carry (columnSum r7 N7) 1,
           carry (columnSum r7 N7) 2,carry (columnSum r7 N7) 3] = [0,0,a7,b7] ∧
          [carry (columnSum r7 N7) N7,carry (columnSum r7 N7) (N7-1),
           carry (columnSum r7 N7) (N7-2),carry (columnSum r7 N7) (N7-3)] = [0,1,1,1-a7]) ∨
       (carry (columnSum r7 N7) N7 = 1 ∧ N7+1 = (M-1) ∧ 5 ≤ N7 ∧
        ∃ a7 b7 h7 : Nat, a7 ≤ 1 ∧ b7 ≤ 1 ∧ h7 ≤ 1 ∧
          [columnSum r7 N7 0,columnSum r7 N7 1,columnSum r7 N7 2] = [14,4+9*a7,5+9*b7] ∧
          [carry (columnSum r7 N7) 0,carry (columnSum r7 N7) 1,
           carry (columnSum r7 N7) 2,carry (columnSum r7 N7) 3] = [0,1,a7,b7] ∧
          [carry (columnSum r7 N7) N7,carry (columnSum r7 N7) (N7-1),
           carry (columnSum r7 N7) (N7-2),carry (columnSum r7 N7) (N7-3)] = [1,a7,b7,h7] ∧
          b7 = 0 ∧ 9 ≤ W ∧
    a7 = 1 ∧ 6 ≤ N7 ∧ ∃ p7 q7 : Nat → Nat, ∃ j7 : Nat, j7 ≤ 1 ∧
        Canonical (orbit 196 (k-8)) p7 N7 ∧
        Admissible N7 (columnSum p7 N7) ∧
        carry (columnSum p7 N7) N7 = 0 ∧
        nextWidth (columnSum p7 N7) N7 = N7 ∧
        (∀ i : Nat, i < N7 →
          nextColumns (columnSum p7 N7) N7 i = columnSum r7 N7 i) ∧
        [(columnSum p7 N7) 0,(columnSum p7 N7) 1,(columnSum p7 N7) 2] = [7,6,12+5*b7] ∧
        [carry (columnSum p7 N7) 0,carry (columnSum p7 N7) 1,carry (columnSum p7 N7) 2,carry (columnSum p7 N7) 3] = [0,0,0,1] ∧
        [carry (columnSum p7 N7) N7,carry (columnSum p7 N7) (N7-1),carry (columnSum p7 N7) (N7-2),carry (columnSum p7 N7) (N7-3)] = [0,0,1,1-b7] ∧
        Canonical (orbit 196 (k-9)) q7 (N7-1) ∧
        Admissible (N7-1) (columnSum q7 (N7-1)) ∧
        carry (columnSum q7 (N7-1)) (N7-1) = 1 ∧
        nextWidth (columnSum q7 (N7-1)) (N7-1) = N7 ∧
        (∀ i : Nat, i < N7 →
          nextColumns (columnSum q7 (N7-1)) (N7-1) i = columnSum p7 N7 i) ∧
        [(columnSum q7 (N7-1)) 0,(columnSum q7 (N7-1)) 1,(columnSum q7 (N7-1)) 2] = [16,9,2+5*b7] ∧
        [carry (columnSum q7 (N7-1)) 0,carry (columnSum q7 (N7-1)) 1,carry (columnSum q7 (N7-1)) 2,carry (columnSum q7 (N7-1)) 3] = [0,1,1,0] ∧
        [carry (columnSum q7 (N7-1)) (N7-1),carry (columnSum q7 (N7-1)) ((N7-1)-1),carry (columnSum q7 (N7-1)) ((N7-1)-2),carry (columnSum q7 (N7-1)) ((N7-1)-3)] = [1,0,0,j7] ∧
        h7 = 0 ∧
        9 ≤ columnSum p7 N7 3 ∧ columnSum p7 N7 3 ≤ 11 ∧
        columnSum r7 N7 3 ≤ 4 ∧
        5 ≤ columnSum s14 (M-1) 3 ∧ columnSum s14 (M-1) 3 ≤ 9))) ∧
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
    ThreeTenFourteenFiveNineGrowthRefinement.actual196_three_ten_fourteen_five_nine_growth_refinement
      k W a d ha hcanon h0 h1 h2
  refine ⟨hW5,hk3,r,L,u,v,t,hL4,hLW,hcanR,hadmR,hnextR,hjoinR,
    hgrowR,hu,hv,ht,hprefixR,hlowR,hhighR,hcorr,hforced,hcorner4,
    hcorner5,hcorner6,?_⟩
  intro ha1
  obtain ⟨hvu,hW7,hk7,hk10,s,M,e,hcanS,hadmS,hM4,hnextS,hjoinS,
    hngS,hML,he,hue,hprefixS,hlowS,hhighS,hcases,hbranch9,hbranch14,hbranch8⟩ :=
    hselected ha1
  refine ⟨hvu,hW7,hk7,hk10,s,M,e,hcanS,hadmS,hM4,hnextS,hjoinS,
    hngS,hML,he,hue,hprefixS,hlowS,hhighS,hcases,hbranch9,?_,hbranch8⟩
  intro hu0 he1
  obtain ⟨hW8,hM7,p14,q14,r14,s14,h14,hh14,
    hcanP14,hadmP14,hngP14,hnextP14,hjoinP14,hpreP14,hlowP14,hhighP14,
    hcanQ14,hadmQ14,hngQ14,hnextQ14,hjoinQ14,hpreQ14,hlowQ14,hhighQ14,
    hcanR14,hadmR14,hgR14,hnextR14,hjoinR14,hpreR14,hlowR14,hhighR14,
    hcanS14,hadmS14,hngS14,hnextS14,hjoinS14,hpreS14,hlowS14,hhighS14,
    htail7⟩ := hbranch14 hu0 he1
  refine ⟨hW8,hM7,p14,q14,r14,s14,h14,hh14,
    hcanP14,hadmP14,hngP14,hnextP14,hjoinP14,hpreP14,hlowP14,hhighP14,
    hcanQ14,hadmQ14,hngQ14,hnextQ14,hjoinQ14,hpreQ14,hlowQ14,hhighQ14,
    hcanR14,hadmR14,hgR14,hnextR14,hjoinR14,hpreR14,hlowR14,hhighR14,
    hcanS14,hadmS14,hngS14,hnextS14,hjoinS14,hpreS14,hlowS14,hhighS14,?_⟩
  obtain ⟨r7,N7,hcanR7,hadmR7,hN4,hnextR7,hjoinR7,hcases7⟩ := htail7
  refine ⟨r7,N7,hcanR7,hadmR7,hN4,hnextR7,hjoinR7,?_⟩
  rcases hcases7 with hng7 | hg7
  · exact Or.inl hng7
  · rcases hg7 with ⟨hgR7,hNW,hN5,a7,b7,h7,ha7,hb7,hh7,
      hpre7,hlow7,hhigh7,hb0,hrest7⟩
    rcases hrest7 with ⟨hW9,ha7one,hN6,p7,q7,j7,hj7,
      hcanP7,hadmP7,hngP7,hnextP7,hjoinP7,hpreP7,hlowP7,hhighP7,
      hcanQ7,hadmQ7,hgQ7,hnextQ7,hjoinQ7,hpreQ7,hlowQ7,hhighQ7⟩
    have hqvals := hpreQ7
    have hrvals := hpre7
    have hqlo := hlowQ7
    have hqhi := hhighQ7
    have hplo := hlowP7
    have hphi := hhighP7
    have hrlo := hlow7
    have hrhi := hhigh7
    have hshi := hhighS14
    simp only [List.cons.injEq, and_true, hb0, Nat.mul_zero,
      Nat.add_zero, Nat.sub_zero] at hqvals hrvals hqlo hqhi hplo hphi hrlo hrhi hshi
    have hfourths := same_growing_bit_zero_fourths
      N7 (M-1) (columnSum q7 (N7-1)) (columnSum p7 N7)
      (columnSum r7 N7) (columnSum s14 (M-1)) j7 h7 hN6 hNW
      hadmQ7 hadmP7 hadmR7 hadmS14 hgQ7 hngP7 hgR7 hj7
      hqvals.2.2 hrvals.2.2 hqlo.2.2.2 hqhi.2.2.2
      hplo.2.2.2 hphi.2.2.2 hrlo.2.2.2 hrhi.2.2.2 hshi.2.2.2
      (hjoinQ7 3 (by omega)) (hjoinP7 3 (by omega))
      (hjoinR7 3 (by omega))
    exact Or.inr ⟨hgR7,hNW,hN5,a7,b7,h7,ha7,hb7,hh7,
      hpre7,hlow7,hhigh7,hb0,hW9,ha7one,hN6,p7,q7,j7,hj7,
      hcanP7,hadmP7,hngP7,hnextP7,hjoinP7,hpreP7,hlowP7,hhighP7,
      hcanQ7,hadmQ7,hgQ7,hnextQ7,hjoinQ7,hpreQ7,hlowQ7,hhighQ7,hfourths⟩

#print axioms actual196_three_ten_fourteen_growing_bit_zero_fourths

end P196.Actual196NongrowthAdjacency.ThreeTenFourteenGrowingBitZeroFourthProfile
