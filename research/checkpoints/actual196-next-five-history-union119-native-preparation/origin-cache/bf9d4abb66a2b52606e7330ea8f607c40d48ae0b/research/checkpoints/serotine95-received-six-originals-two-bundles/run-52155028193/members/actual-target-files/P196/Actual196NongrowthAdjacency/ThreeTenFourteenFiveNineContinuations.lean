import P196.Foundations.LychrelDigitSums
import P196.Actual196NongrowthAdjacency.ThreeTenFourteenClockCompleteContinuations
import P196.Actual196NongrowthAdjacency.FiveNineSmallIncomingProfile
import P196.Actual196NongrowthAdjacency.FiveNineUpperSmallIncomingProfile
import P196.Actual196NongrowthAdjacency.FiveNineNineIncomingProfile

/-!
SAME-history composition of accepted FiveNine public interfaces.

All original selected310 and finite-clock witness fields remain present.
Only the two existing clock-(k-6) FiveNine rows gain incoming conclusions.
The 2/3/7/8 cases call their accepted public suppliers without reproducing
any scalar classification. The 9 case retains both modes and composes the
accepted growing-arm selection on its SAME returned canonical predecessor.
Its original ambient width is at least 9; the tail-7 arm has width at least 8.

Root95 assigned the continuation. R126 recovered the exact accepted APIs
and authored this composition. All new source remains uncompiled.
-/

namespace P196.Actual196NongrowthAdjacency.ThreeTenFourteenFiveNineContinuations

open DecimalDigits FoldedDecimal Lychrel196

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem five_nine_nine_history
    (k W B : Nat) (d : Nat → Nat)
    (hk : 4 ≤ k) (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (hB : W+2 = B)
    (h0 : columnSum d W 0 = 5)
    (h1 : columnSum d W 1 = 9)
    (h2 : columnSum d W 2 = 9) :
    ∃ r : Nat → Nat, ∃ L : Nat,
      Canonical (orbit 196 (k-1)) r L ∧
      Admissible L (columnSum r L) ∧ 4 ≤ L ∧
      nextWidth (columnSum r L) L = W ∧
      (∀ i : Nat, i < W → nextColumns (columnSum r L) L i = columnSum d W i) ∧
      ((carry (columnSum r L) L = 0 ∧ L = W ∧
        ∃ a b : Nat, a ≤ 1 ∧ b ≤ 1 ∧ a ≤ b ∧
          [columnSum r L 0,columnSum r L 1,columnSum r L 2] = [2,9+5*a,9+5*b] ∧
          [carry (columnSum r L) 0,carry (columnSum r L) 1,
           carry (columnSum r L) 2,carry (columnSum r L) 3] = [0,0,a,b] ∧
          [carry (columnSum r L) L,carry (columnSum r L) (L-1),
           carry (columnSum r L) (L-2),carry (columnSum r L) (L-3)] = [0,1,1,1-a]) ∨
       (carry (columnSum r L) L = 1 ∧ L+1 = W ∧ 5 ≤ L ∧
        ∃ a b h : Nat, a ≤ 1 ∧ b ≤ 1 ∧ h ≤ 1 ∧
          [columnSum r L 0,columnSum r L 1,columnSum r L 2] = [14,4+9*a,5+9*b] ∧
          [carry (columnSum r L) 0,carry (columnSum r L) 1,
           carry (columnSum r L) 2,carry (columnSum r L) 3] = [0,1,a,b] ∧
          [carry (columnSum r L) L,carry (columnSum r L) (L-1),
           carry (columnSum r L) (L-2),carry (columnSum r L) (L-3)] = [1,a,b,h] ∧
          9 ≤ B ∧
    a = 1 ∧ 6 ≤ L ∧ ∃ p q : Nat → Nat, ∃ j : Nat, j ≤ 1 ∧
        Canonical (orbit 196 (k-2)) p L ∧
        Admissible L (columnSum p L) ∧
        carry (columnSum p L) L = 0 ∧
        nextWidth (columnSum p L) L = L ∧
        (∀ i : Nat, i < L →
          nextColumns (columnSum p L) L i = columnSum r L i) ∧
        [(columnSum p L) 0,(columnSum p L) 1,(columnSum p L) 2] = [7,6,12+5*b] ∧
        [carry (columnSum p L) 0,carry (columnSum p L) 1,carry (columnSum p L) 2,carry (columnSum p L) 3] = [0,0,0,1] ∧
        [carry (columnSum p L) L,carry (columnSum p L) (L-1),carry (columnSum p L) (L-2),carry (columnSum p L) (L-3)] = [0,0,1,1-b] ∧
        Canonical (orbit 196 (k-3)) q (L-1) ∧
        Admissible (L-1) (columnSum q (L-1)) ∧
        carry (columnSum q (L-1)) (L-1) = 1 ∧
        nextWidth (columnSum q (L-1)) (L-1) = L ∧
        (∀ i : Nat, i < L →
          nextColumns (columnSum q (L-1)) (L-1) i = columnSum p L i) ∧
        [(columnSum q (L-1)) 0,(columnSum q (L-1)) 1,(columnSum q (L-1)) 2] = [16,9,2+5*b] ∧
        [carry (columnSum q (L-1)) 0,carry (columnSum q (L-1)) 1,carry (columnSum q (L-1)) 2,carry (columnSum q (L-1)) 3] = [0,1,1,0] ∧
        [carry (columnSum q (L-1)) (L-1),carry (columnSum q (L-1)) ((L-1)-1),carry (columnSum q (L-1)) ((L-1)-2),carry (columnSum q (L-1)) ((L-1)-3)] = [1,0,0,j])) := by
  obtain ⟨r,L,hcanR,hadmR,hL4,hnextR,hjoinR,hmode⟩ :=
    FiveNineNineIncomingProfile.actual196_five_nine_nine_incoming_profile
      k W d (by omega) hcanon hW h0 h1 h2
  refine ⟨r,L,hcanR,hadmR,hL4,hnextR,hjoinR,?_⟩
  rcases hmode with hng | ⟨hg,hLW,hL5,a,b,h,ha,hb,hh,hprefix,hlow,hhigh⟩
  · exact Or.inl hng
  · have hvalues := hprefix
    simp only [List.cons.injEq, and_true] at hvalues
    rcases hvalues with ⟨hr0,hr1,hr2⟩
    have hselected :=
      FiveNineNineIncomingProfile.actual196_fourteen_four_five_selected_growth
        (k-1) L a b r (by omega) hcanR hL5 ha hb hr0 hr1 hr2
    simp only [Nat.sub_sub, Nat.reduceAdd] at hselected
    have hL6 : 6 ≤ L := hselected.2.1
    exact Or.inr ⟨hg,hLW,hL5,a,b,h,ha,hb,hh,hprefix,hlow,hhigh,by omega,hselected⟩

theorem actual196_three_ten_fourteen_five_nine_continuations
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
          9 ≤ W ∧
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
        [carry (columnSum q7 (N7-1)) (N7-1),carry (columnSum q7 (N7-1)) ((N7-1)-1),carry (columnSum q7 (N7-1)) ((N7-1)-2),carry (columnSum q7 (N7-1)) ((N7-1)-3)] = [1,0,0,j7]))) ∧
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
    ThreeTenFourteenClockCompleteContinuations.actual196_three_ten_fourteen_clock_complete_continuations
      k W a d ha hcanon h0 h1 h2
  refine ⟨hW5,hk3,r,L,u,v,t,hL4,hLW,hcanR,hadmR,hnextR,hjoinR,
    hgrowR,hu,hv,ht,hprefixR,hlowR,hhighR,hcorr,hforced,hcorner4,
    hcorner5,hcorner6,?_⟩
  intro ha1
  obtain ⟨hvu,hW7,hk7,hk10,s,M,e,hcanS,hadmS,hM4,hnextS,hjoinS,
    hngS,hML,he,hue,hprefixS,hlowS,hhighS,hcases,hbranch9,hbranch14,hbranch8⟩ :=
    hselected ha1
  refine ⟨hvu,hW7,hk7,hk10,s,M,e,hcanS,hadmS,hM4,hnextS,hjoinS,
    hngS,hML,he,hue,hprefixS,hlowS,hhighS,hcases,?_,?_,hbranch8⟩
  · intro hu0 he0
    obtain ⟨hM6,p9,q9,r9,s9,N9,b9,c9,
      h9,hN5,hNM,hb9,hc9,hh9,hcanP9,hadmP9,
      hnextP9,hjoinP9,hngP9,hpreP9,hlowP9,hhighP9,hcanQ9,hadmQ9,
      hnextQ9,hjoinQ9,hngQ9,hpreQ9,hlowQ9,hhighQ9,hcanR9,hadmR9,
      hnextR9,hjoinR9,hgR9,hpreR9,hlowR9,hhighR9,hcanS9,hadmS9,
      hnextS9,hjoinS9,hngS9,hpreS9,hlowS9,hhighS9⟩ := hbranch9 hu0 he0
    have hvalues := hpreS9
    simp only [List.cons.injEq, and_true] at hvalues
    rcases hvalues with ⟨hs0,hs1,hs2⟩
    refine ⟨hM6,p9,q9,r9,s9,N9,b9,c9,
      h9,hN5,hNM,hb9,hc9,hh9,hcanP9,hadmP9,
      hnextP9,hjoinP9,hngP9,hpreP9,hlowP9,hhighP9,hcanQ9,hadmQ9,
      hnextQ9,hjoinQ9,hngQ9,hpreQ9,hlowQ9,hhighQ9,hcanR9,hadmR9,
      hnextR9,hjoinR9,hgR9,hpreR9,hlowR9,hhighR9,hcanS9,hadmS9,
      hnextS9,hjoinS9,hngS9,hpreS9,hlowS9,hhighS9,?_,?_,
      ?_,?_⟩
    · intro hb hc
      have htail : columnSum s9 N9 2 = 2 := by omega
      have hchain :=
        FiveNineSmallIncomingProfile.actual196_five_nine_two_incoming_profile
          (k-6) N9 s9 (by omega) hcanS9 hN5 hs0 hs1 htail
      simpa only [Nat.sub_sub, Nat.reduceAdd] using hchain
    · intro hb hc
      have htail : columnSum s9 N9 2 = 3 := by omega
      have hchain :=
        FiveNineSmallIncomingProfile.actual196_five_nine_three_incoming_profile
          (k-6) N9 s9 (by omega) hcanS9 hN5 hs0 hs1 htail
      simpa only [Nat.sub_sub, Nat.reduceAdd] using hchain
    · intro hb hc
      have htail : columnSum s9 N9 2 = 7 := by omega
      have hchain :=
        FiveNineUpperSmallIncomingProfile.actual196_five_nine_seven_incoming_profile
          (k-6) N9 s9 (by omega) hcanS9 hN5 hs0 hs1 htail
      have hN6 : 6 ≤ N9 := hchain.1
      refine ⟨by omega, ?_⟩
      simpa only [Nat.sub_sub, Nat.reduceAdd] using hchain
    · intro hb hc
      have htail : columnSum s9 N9 2 = 8 := by omega
      have hchain :=
        FiveNineUpperSmallIncomingProfile.actual196_five_nine_eight_incoming_profile
          (k-6) N9 s9 (by omega) hcanS9 hN5 hs0 hs1 htail
      simpa only [Nat.sub_sub, Nat.reduceAdd] using hchain
  · intro hu0 he1
    obtain ⟨hW8,hM7,p14,q14,r14,s14,h14,hh14,
      hcanP14,hadmP14,hngP14,hnextP14,hjoinP14,hpreP14,hlowP14,hhighP14,
      hcanQ14,hadmQ14,hngQ14,hnextQ14,hjoinQ14,hpreQ14,hlowQ14,hhighQ14,
      hcanR14,hadmR14,hgR14,hnextR14,hjoinR14,hpreR14,hlowR14,hhighR14,
      hcanS14,hadmS14,hngS14,hnextS14,hjoinS14,hpreS14,hlowS14,hhighS14⟩ := hbranch14 hu0 he1
    have hvalues := hpreS14
    simp only [List.cons.injEq, and_true] at hvalues
    rcases hvalues with ⟨hs0,hs1,hs2⟩
    refine ⟨hW8,hM7,p14,q14,r14,s14,h14,hh14,
      hcanP14,hadmP14,hngP14,hnextP14,hjoinP14,hpreP14,hlowP14,hhighP14,
      hcanQ14,hadmQ14,hngQ14,hnextQ14,hjoinQ14,hpreQ14,hlowQ14,hhighQ14,
      hcanR14,hadmR14,hgR14,hnextR14,hjoinR14,hpreR14,hlowR14,hhighR14,
      hcanS14,hadmS14,hngS14,hnextS14,hjoinS14,hpreS14,hlowS14,hhighS14,
      ?_⟩
    have hchain := five_nine_nine_history
      (k-6) (M-1) W s14 (by omega) hcanS14 (by omega) (by omega) hs0 hs1 hs2
    simpa only [Nat.sub_sub, Nat.reduceAdd] using hchain

#print axioms actual196_three_ten_fourteen_five_nine_continuations

end P196.Actual196NongrowthAdjacency.ThreeTenFourteenFiveNineContinuations
