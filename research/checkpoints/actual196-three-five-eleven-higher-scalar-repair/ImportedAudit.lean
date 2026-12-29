import P196.Actual196NongrowthAdjacency.ThreeFiveElevenHigherSelection

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection
open Agent107.FoldedTransducer
open Direct196Overflow.BTenEighteenZeroNineReturn
open Actual196TwoFourteenOuterAncestry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 6 ≤ W)
    (h0 : columnSum d W 0 = 3) (h1 : columnSum d W 1 = 5)
    (h2 : columnSum d W 2 = 11) :
    3 ≤ k ∧ ∃ p q r : Nat → Nat, ∃ L : Nat,
      Canonical (orbit 196 (k-1)) p L ∧
      Canonical (orbit 196 (k-2)) q L ∧
      Canonical (orbit 196 (k-3)) r L ∧
      Admissible L (columnSum p L) ∧ Admissible L (columnSum q L) ∧
      Admissible L (columnSum r L) ∧ 5 ≤ L ∧ L+1 = W ∧
      [columnSum p L 0,columnSum p L 1,columnSum p L 2] = [12,2,18] ∧
      [columnSum q L 0,columnSum q L 1,columnSum q L 2] = [6,1,9] ∧
      [columnSum r L 0,columnSum r L 1,columnSum r L 2] = [3,0,9] ∧
      carry (columnSum p L) L = 1 ∧
      carry (columnSum q L) L = 0 ∧ carry (columnSum r L) L = 0 ∧
      nextWidth (columnSum p L) L = W ∧
      nextWidth (columnSum q L) L = L ∧ nextWidth (columnSum r L) L = L ∧
      (∀ i : Nat, i < W → nextColumns (columnSum p L) L i = columnSum d W i) ∧
      (∀ i : Nat, i < L → nextColumns (columnSum q L) L i = columnSum p L i) ∧
      (∀ i : Nat, i < L → nextColumns (columnSum r L) L i = columnSum q L i) ∧
      [carry (columnSum p L) 0,carry (columnSum p L) 1,
       carry (columnSum p L) 2,carry (columnSum p L) 3] = [0,1,0,1] ∧
      carry (columnSum p L) (L-1) = 0 ∧ carry (columnSum p L) (L-2) = 1 ∧
      [carry (columnSum q L) 0,carry (columnSum q L) 1,
       carry (columnSum q L) 2,carry (columnSum q L) 3] = [0,0,0,0] ∧
      [carry (columnSum q L) L,carry (columnSum q L) (L-1),
       carry (columnSum q L) (L-2),carry (columnSum q L) (L-3)] = [0,0,0,0] ∧
      [carry (columnSum r L) 0,carry (columnSum r L) 1,
       carry (columnSum r L) 2,carry (columnSum r L) 3] = [0,0,0,0] ∧
      [carry (columnSum r L) L,carry (columnSum r L) (L-1),
       carry (columnSum r L) (L-2),carry (columnSum r L) (L-3)] = [0,0,1,1] ∧
    (k-3)-1 < (k-3) ∧ ∃ s : Nat → Nat, ∃ J : Nat,
      Canonical (orbit 196 ((k-3)-1)) s J ∧ Admissible J (columnSum s J) ∧
      5 ≤ J ∧ J = L ∧ carry (columnSum s J) J = 0 ∧
      nextWidth (columnSum s J) J = L ∧
      (∀ i : Nat, i < L → nextColumns (columnSum s J) J i = columnSum r L i) ∧
      ∃ e : Nat, e ≤ 1 ∧ e = carry (columnSum s J) (J-4) ∧
        [columnSum s J 0,columnSum s J 1,columnSum s J 2] = [1,10,9] ∧
        [carry (columnSum s J) 0,carry (columnSum s J) 1,
         carry (columnSum s J) 2,carry (columnSum s J) 3,
         carry (columnSum s J) 4] = [0,0,1,1,(columnSum s J 3+1)/10] ∧
        [carry (columnSum s J) J,carry (columnSum s J) (J-1),
         carry (columnSum s J) (J-2),carry (columnSum s J) (J-3),
         carry (columnSum s J) (J-4)] = [0,1,0,0,e] ∧
        columnSum s J 3+e < 10 ∧
        columnSum r L 3 = (columnSum s J 3+1)%10+(columnSum s J 3+e)%10 ∧
      ∃ f g : Nat, f ≤ 1 ∧ g ≤ 1 ∧
        f = carry (columnSum q L) (L-4) ∧
        g = carry (columnSum r L) (L-4) ∧
        carry (columnSum q L) 4 = 0 ∧
        columnSum q L 3+f < 10 ∧
        columnSum p L 3 = 2*columnSum q L 3+f ∧
        carry (columnSum r L) 4 = columnSum r L 3/10 ∧
        1 = (columnSum r L 3+g)/10 ∧
        columnSum q L 3+10*(carry (columnSum r L) 4+1) =
          2*columnSum r L 3+g ∧
        columnSum q L 3 ≤ 9 ∧
        9 ≤ columnSum r L 3 ∧ columnSum r L 3 ≤ 14 ∧
        (columnSum s J 3 = 4 ∨ columnSum s J 3 = 5 ∨
         columnSum s J 3 = 6 ∨ columnSum s J 3 = 9) ∧
        (columnSum s J 3 = 9 → e = 0 ∧ columnSum r L 3 = 9) ∧
        5 ≤ k ∧ 8 ≤ W ∧
      ∃ t : Nat → Nat, ∃ K u v : Nat,
        Canonical (orbit 196 (((k-3)-1)-1)) t K ∧ K+1 = J ∧ 6 ≤ K ∧
        nextWidth (columnSum t K) K = J ∧
        (∀ i : Nat, i < J → nextColumns (columnSum t K) K i = columnSum s J i) ∧
        carry (columnSum t K) K = 1 ∧ u < 2 ∧ v < 2 ∧ u ≤ v ∧
        wordPrefix (columnSum t K) 3 = [10,18,9*u] ∧
        carry (columnSum t K) 1 = 1 ∧ carry (columnSum t K) 2 = 1 ∧
        carry (columnSum t K) 3 = u ∧ carry (columnSum t K) (K-1) = 1 ∧
        carry (columnSum t K) (K-2) = u ∧ carry (columnSum t K) (K-3) = v ∧
        Admissible K (columnSum t K) ∧ K < J ∧
        ∃ b : Nat, b ≤ 1 ∧ b = carry (columnSum t K) (K-4) ∧
          carry (columnSum t K) 4 = (columnSum t K 3+u)/10 ∧
          v = (columnSum t K 3+b)/10 ∧
          columnSum s J 3 = (columnSum t K 3+u)%10+(9*u+v)%10 ∧
          columnSum s J 3 ≤ 10 ∧
          ((columnSum s J 3 ≤ 9 ∧
            columnSum t K 3 = columnSum s J 3+9*v ∧
            wordPrefix (columnSum t K) 4 = [10,18,9*u,columnSum s J 3+9*v] ∧
            carry (columnSum t K) 4 = v ∧
            (columnSum s J 3 = 0 → u = v ∧ (v = 1 → b = 1))) ∨
           (columnSum s J 3 = 10 ∧ u = 0 ∧ v = 1 ∧
            columnSum t K 3 = 9 ∧ b = 1 ∧ carry (columnSum t K) 4 = 0 ∧
            wordPrefix (columnSum t K) 4 = [10,18,0,9])) ∧
          Canonical (orbit 196 (k-5)) t K ∧ K+2 = W ∧
          columnSum t K 3 = columnSum s J 3+9*v ∧
          wordPrefix (columnSum t K) 4 = [10,18,9*u,columnSum s J 3+9*v] ∧
          carry (columnSum t K) 4 = v ∧
          v = 1 ∧ carry (columnSum t K) 4 = 1 ∧
          wordPrefix (columnSum t K) 4 = [10,18,9*u,columnSum s J 3+9] ∧
          (u = 0 →
            (columnSum s J 3 = 5 ∨ columnSum s J 3 = 6 ∨ columnSum s J 3 = 9) ∧
            (columnSum t K 3 = 14 ∨ columnSum t K 3 = 15 ∨ columnSum t K 3 = 18)) ∧
          (u = 1 →
            (columnSum s J 3 = 4 ∨ columnSum s J 3 = 5 ∨ columnSum s J 3 = 6) ∧
            (columnSum t K 3 = 13 ∨ columnSum t K 3 = 14 ∨ columnSum t K 3 = 15)) ∧
          (columnSum s J 3 = 4 → u = 1) ∧
          (columnSum s J 3 = 9 → u = 0) ∧
          (u = 1 → columnSum s J 3 = 4 ∧ columnSum t K 3 = 13 ∧
          8≤K ∧ 10≤W ∧ 10≤k ∧
          (columnSum d W 3 = 9 ∨ columnSum d W 3 = 10 ∨
           columnSum d W 3 = 11 ∨ columnSum d W 3 = 12 ∨ columnSum d W 3 = 18) ∧
          (TenEighteenEarlierAt (k-5) K 1 t ∧ 5≤(k-5) ∧ 8≤K ∧
    (columnSum t K 3=14 → 9≤K) ∧
    ∃ (p : Nat → Nat) (L : Nat),
      Canonical (orbit 196 ((k-5)-1)) p L ∧ Admissible L (columnSum p L) ∧
      L=K ∧ 8≤L ∧ nextWidth (columnSum p L) L=K ∧
      (∀ i, i<K → nextColumns (columnSum p L) L i=columnSum t K i) ∧
      carry (columnSum p L) L=0 ∧
      wordPrefix (columnSum p L) 3=[5,9,4] ∧
      ∃ c : Nat, c<2 ∧ carry (columnSum p L) (L-4)=c ∧
      [carry (columnSum p L) 0,carry (columnSum p L) 1,
       carry (columnSum p L) 2,carry (columnSum p L) 3,
       carry (columnSum p L) 4]=[0,0,0,0,1] ∧
      [carry (columnSum p L) L,carry (columnSum p L) (L-1),
       carry (columnSum p L) (L-2),carry (columnSum p L) (L-3),
       carry (columnSum p L) (L-4)]=[0,0,0,1,c] ∧
      actualState L (columnSum p L) 1=⟨0,0,0,-1,true⟩ ∧
      actualState L (columnSum p L) 2=⟨0,0,0,-1,true⟩ ∧
      actualState L (columnSum p L) 3=⟨0,0,1,-1,true⟩ ∧
      actualState L (columnSum p L) 4=⟨0,1,c,-1,true⟩ ∧
      SevenColumn.NoOverflow [10,18,9,columnSum t K 3]
        (wordPrefix (columnSum p L) 4) 0 0 ∧
      SevenColumn.carry (columnSum p L 3) (carry (columnSum p L) (L-4))=1 ∧
      columnSum t K 3=
        columnSum p L 3%10+(columnSum p L 3+carry (columnSum p L) (L-4))%10 ∧
      ((columnSum t K 3=13 ∧ columnSum p L 3=16 ∧ c=1) ∨
       (columnSum t K 3=14 ∧ columnSum p L 3=17 ∧ c=0) ∨
       (columnSum t K 3=15 ∧ columnSum p L 3=17 ∧ c=1)) ∧
      (L=8 → c=1) ∧
      (FiveNineEarlierAt ((k-5)-1) L 1 p ∧ 8≤L ∧
    ∃ (q : Nat → Nat) (R : Nat),
      Canonical (orbit 196 (((k-5)-1)-1)) q R ∧ Admissible R (columnSum q R) ∧
      R=L ∧ 8≤R ∧ nextWidth (columnSum q R) R=L ∧
      (∀ i, i<L → nextColumns (columnSum q R) R i=columnSum p L i) ∧
      carry (columnSum q R) R=0 ∧
      ((columnSum p L 3=16 ∧
        wordPrefix (columnSum q R) 4=[2,14,11,17] ∧
        [carry (columnSum q R) 0,carry (columnSum q R) 1,
         carry (columnSum q R) 2,carry (columnSum q R) 3,
         carry (columnSum q R) 4]=[0,0,1,1,1] ∧
        [carry (columnSum q R) R,carry (columnSum q R) (R-1),
         carry (columnSum q R) (R-2),carry (columnSum q R) (R-3),
         carry (columnSum q R) (R-4)]=[0,1,1,1,1] ∧
        actualState R (columnSum q R) 1=⟨0,0,1,-1,true⟩ ∧
        actualState R (columnSum q R) 2=⟨0,1,1,-1,true⟩ ∧
        actualState R (columnSum q R) 3=⟨0,1,1,-1,true⟩ ∧
        actualState R (columnSum q R) 4=⟨0,1,1,-1,true⟩ ∧
        carry (columnSum q R) 4=(columnSum q R 3+1)/10 ∧
        1=(columnSum q R 3+carry (columnSum q R) (R-4))/10 ∧
        columnSum p L 3+10*(carry (columnSum q R) 4+1)=
          2*columnSum q R 3+1+carry (columnSum q R) (R-4) ∧
        TwoFourteenIncomingHistory (((k-5)-1)-1) R q) ∨
       (columnSum p L 3=17 ∧
        wordPrefix (columnSum q R) 4=[2,9,12,8] ∧
        [carry (columnSum q R) 0,carry (columnSum q R) 1,
         carry (columnSum q R) 2,carry (columnSum q R) 3,
         carry (columnSum q R) 4]=[0,0,0,1,0] ∧
        [carry (columnSum q R) R,carry (columnSum q R) (R-1),
         carry (columnSum q R) (R-2),carry (columnSum q R) (R-3),
         carry (columnSum q R) (R-4)]=[0,1,1,0,0] ∧
        actualState R (columnSum q R) 1=⟨0,0,1,-1,true⟩ ∧
        actualState R (columnSum q R) 2=⟨0,0,1,-1,true⟩ ∧
        actualState R (columnSum q R) 3=⟨0,1,0,-1,true⟩ ∧
        actualState R (columnSum q R) 4=⟨0,0,0,-1,true⟩ ∧
        carry (columnSum q R) 4=(columnSum q R 3+1)/10 ∧
        0=(columnSum q R 3+carry (columnSum q R) (R-4))/10 ∧
        columnSum p L 3+10*(carry (columnSum q R) 4+0)=
          2*columnSum q R 3+1+carry (columnSum q R) (R-4))))) ∧ columnSum t K 3=13) ∧
          (u = 1 ↔ columnSum s J 3 = 4) := by
  exact P196.Actual196NongrowthAdjacency.ThreeFiveElevenHigherSelection.actual196_three_five_eleven_higher_selection k W d hcanon hW h0 h1 h2

#print axioms P196.Actual196NongrowthAdjacency.ThreeFiveElevenHigherSelection.actual196_three_five_eleven_higher_selection
