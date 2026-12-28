import P196.Foundations.LychrelDigitSums
import P196.Actual196NongrowthAdjacency.ThreeTenFourteenGrowingBitZeroFourthProfile

/-!
SOURCE_ONLY_UNCOMPILED.

This consumer retains the complete parent actual-history statement and
adds only that the SAME r7 in its u=0/e=1 branch is nongrowing.
The contradiction uses the retained s14 -> r14 -> q14 maps and cuts,
together with the parent's fourth-column bounds. No new row is chosen.

Root95 supplied the forward-bound source. R126 independently found and
authored this next closure; Root95 separately checked the symbolic chain.
The parent and this source remain native pending. No global FiveNineNine
obstruction, actual occurrence, phase transport or P196 resolution is claimed.
-/

namespace P196.Actual196NongrowthAdjacency.ThreeTenFourteenFiveNineNongrowingSelection

open DecimalDigits FoldedDecimal Lychrel196

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem same_forward_fourth_contradiction
    (L W : Nat) (s r q : Nat → Nat)
    (hL : 4 ≤ L) (hLW : L+1 = W)
    (haS : Admissible L s) (haR : Admissible L r)
    (haQ : Admissible W q)
    (hngS : carry s L = 0) (hgR : carry r L = 1)
    (hsLow3 : carry s 3 = 0) (hsHigh3 : carry s (L-3) = 0)
    (hr2 : r 2 = 18) (hrLow3 : carry r 3 = 1)
    (hqHigh3 : carry q (W-3) = 0)
    (hSR : nextColumns s L 3 = r 3)
    (hRQ : nextColumns r L 3 = q 3)
    (hsLower : 5 ≤ s 3) (hsUpper : s 3 ≤ 9) : False := by
  have hindex : L-1-3 = L-4 := by omega
  have hsLow := (folded_carry_transition s L 3
    (by omega) haS.2.2.2.1).1
  simp only [Nat.reduceAdd, hsLow3, Nat.add_zero] at hsLow
  have hsLow4 : carry s 4 = 0 := by omega
  have hsEmit := next_column_no_overflow s L 3
    (by omega) haS.2.2.2.1 hngS
  simp only [Nat.reduceAdd, hindex, hSR, hsLow3, hsHigh3,
    hsLow4, Nat.add_zero, Nat.zero_add, Nat.mul_zero] at hsEmit
  have hrLower : 10 ≤ r 3 := by omega
  have hrUpper := haR.2.2.1 3 (by omega)
  have hrHigh4 := carry_bounded r L haR.2.2.1 (L-4) (Nat.sub_le L 4)
  have hrHigh := (folded_carry_transition r L 3
    (by omega) haR.2.2.2.1).2
  simp only [hindex] at hrHigh
  have hrHigh3 : carry r (L-3) = 1 := by omega
  have hdelayIndex : L-1-2 = L-3 := by omega
  have hrDelay := folded_delay_update r L 2 (by omega) haR.2.2.2.1
  simp only [Nat.reduceAdd, hdelayIndex, hr2, hrHigh3, Nat.reduceMod] at hrDelay
  have hrEmit := folded_emission_overflow r L 3 (by omega) hgR
  rw [hrDelay, hrLow3, hRQ] at hrEmit
  have hrMod : (r 3+1)%10+9 = r 3 := by omega
  have hqLower : 10 ≤ q 3 := by
    rw [hrEmit, hrMod]
    exact hrLower
  have hqHigh := (folded_carry_transition q W 3
    (by omega) haQ.2.2.2.1).2
  rw [hqHigh3] at hqHigh
  omega

theorem actual196_three_ten_fourteen_five_nine_nongrowing_selection
    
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
      carry (columnSum r7 N7) N7 = 0 ∧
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
    ThreeTenFourteenGrowingBitZeroFourthProfile.actual196_three_ten_fourteen_growing_bit_zero_fourths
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
  · exact ⟨hng7.1,Or.inl hng7⟩
  · rcases hg7 with ⟨_hgR7,_hNW,_hN5,_a7,_b7,_h7,_ha7,_hb7,_hh7,
      _hpre7,_hlow7,_hhigh7,_hb0,hrest7⟩
    rcases hrest7 with ⟨_hW9,_ha7one,_hN6,_p7,_q7,_j7,_hj7,
      _hcanP7,_hadmP7,_hngP7,_hnextP7,_hjoinP7,_hpreP7,_hlowP7,_hhighP7,
      _hcanQ7,_hadmQ7,_hgQ7,_hnextQ7,_hjoinQ7,_hpreQ7,_hlowQ7,_hhighQ7,
      hfourths⟩
    rcases hfourths with ⟨_hh7zero,_hPlo,_hPhi,_hRhi,hTlo,hThi⟩
    have hslo := hlowS14
    have hshi := hhighS14
    have hrvals := hpreR14
    have hrlo := hlowR14
    have hqhi := hhighQ14
    simp only [List.cons.injEq, and_true] at hslo hshi hrvals hrlo hqhi
    have hfalse := same_forward_fourth_contradiction
      (M-1) M (columnSum s14 (M-1)) (columnSum r14 (M-1))
      (columnSum q14 M) (by omega) (by omega)
      hadmS14 hadmR14 hadmQ14 hngS14 hgR14
      hslo.2.2.2 hshi.2.2.2 hrvals.2.2 hrlo.2.2.2 hqhi.2.2.2
      (hjoinS14 3 (by omega)) (hjoinR14 3 (by omega)) hTlo hThi
    exact False.elim hfalse

#print axioms actual196_three_ten_fourteen_five_nine_nongrowing_selection

end P196.Actual196NongrowthAdjacency.ThreeTenFourteenFiveNineNongrowingSelection
