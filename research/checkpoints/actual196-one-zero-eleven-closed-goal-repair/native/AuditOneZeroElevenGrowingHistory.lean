import P196.Actual196NongrowthAdjacency.OneZeroElevenGrowingHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false

example
    (k W : Nat) (d : Nat → Nat) (hW : 5≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[1,0,11]) :
    4≤k ∧ 7≤W ∧ 1≤columnSum d W 3 ∧ columnSum d W 3≤11 ∧
    ∃ (e : Nat → Nat) (K : Nat),
      Canonical (orbit 196 (k-1)) e K ∧ Admissible K (columnSum e K) ∧
      K+1=W ∧ 6≤K ∧ nextWidth (columnSum e K) K=W ∧
      (∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      wordPrefix (columnSum e K) 3=[10,9,1] ∧
      SevenColumn.OverflowTail [0,11,columnSum d W 3]
        (segment (columnSum e K) 1 3) 10 1 1 ∧
      ∃ g n : Nat, g≤1 ∧ n≤1 ∧
        g=DecimalDigits.carry (columnSum e K) (K-3) ∧
        n=DecimalDigits.carry (columnSum e K) (K-4) ∧
        [DecimalDigits.carry (columnSum e K) 0,DecimalDigits.carry (columnSum e K) 1,
         DecimalDigits.carry (columnSum e K) 2,DecimalDigits.carry (columnSum e K) 3,
         DecimalDigits.carry (columnSum e K) 4]=[0,1,1,0,columnSum e K 3/10] ∧
        [DecimalDigits.carry (columnSum e K) K,DecimalDigits.carry (columnSum e K) (K-1),
         DecimalDigits.carry (columnSum e K) (K-2),DecimalDigits.carry (columnSum e K) (K-3),
         DecimalDigits.carry (columnSum e K) (K-4)]=[1,0,0,g,n] ∧
        actualState K (columnSum e K) 1=⟨1,1,0,0,true⟩ ∧
        actualState K (columnSum e K) 2=⟨1,1,0,9,true⟩ ∧
        actualState K (columnSum e K) 3=⟨1,0,g,Int.ofNat (1+g),true⟩ ∧
        actualState K (columnSum e K) 4=
          ⟨1,columnSum e K 3/10,n,Int.ofNat ((columnSum e K 3+n)%10),true⟩ ∧
        DecimalDigits.carry (columnSum e K) 4=columnSum e K 3/10 ∧
        g=(columnSum e K 3+n)/10 ∧
        columnSum d W 3=columnSum e K 3%10+(1+g)%10 ∧
        (K=6 → columnSum e K 3=1 ∧ g=0 ∧ columnSum d W 3=2) := by
  exact P196.Actual196NongrowthAdjacency.OneZeroElevenGrowingHistory.actual196_one_zero_eleven_growing_history k W d hW hcanon hprefix

example
    (k W u : Nat) (d : Nat → Nat) (hW : 5≤W) (hu : u≤9)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[16,9,u]) :
    7≤k ∧
    ∃ (p : Nat → Nat) (L v : Nat),
      Canonical (orbit 196 (k-1)) p L ∧ Admissible L (columnSum p L) ∧
      L=W ∧ 5≤L ∧ nextWidth (columnSum p L) L=W ∧
      (∀ i, i<W → nextColumns (columnSum p L) L i=columnSum d W i) ∧
      DecimalDigits.carry (columnSum p L) L=0 ∧
      wordPrefix (columnSum p L) 3=[8,4,v] ∧
      9≤v ∧ v≤14 ∧
      SevenColumn.NoOverflow [16,9,u,columnSum d W 3]
        (wordPrefix (columnSum p L) 4) 0 0 ∧
      ∃ aP bP fP : Nat,
        (aP≤1 ∧ bP≤1 ∧ fP≤1 ∧
        aP=DecimalDigits.carry (columnSum p L) 3 ∧
        bP=DecimalDigits.carry (columnSum p L) (L-3) ∧
        fP=DecimalDigits.carry (columnSum p L) (L-4) ∧
        [DecimalDigits.carry (columnSum p L) 0,DecimalDigits.carry (columnSum p L) 1,
         DecimalDigits.carry (columnSum p L) 2,DecimalDigits.carry (columnSum p L) 3,
         DecimalDigits.carry (columnSum p L) 4]=[0,0,0,aP,(columnSum p L 3+aP)/10] ∧
        [DecimalDigits.carry (columnSum p L) L,DecimalDigits.carry (columnSum p L) (L-1),
         DecimalDigits.carry (columnSum p L) (L-2),DecimalDigits.carry (columnSum p L) (L-3),
         DecimalDigits.carry (columnSum p L) (L-4)]=[0,0,1,bP,fP] ∧
        actualState L (columnSum p L) 1=⟨0,0,0,-1,true⟩ ∧
        actualState L (columnSum p L) 2=⟨0,0,1,-1,true⟩ ∧
        actualState L (columnSum p L) 3=⟨0,aP,bP,-1,true⟩ ∧
        actualState L (columnSum p L) 4=⟨0,(columnSum p L 3+aP)/10,fP,-1,true⟩ ∧
        aP=(columnSum p L 2)/10 ∧ 1=(columnSum p L 2+bP)/10 ∧
        columnSum d W 2+10*(aP+1)=2*columnSum p L 2+bP ∧
        bP=(columnSum p L 3+fP)/10 ∧
        columnSum d W 3+10*(DecimalDigits.carry (columnSum p L) 4+bP)=
          2*columnSum p L 3+aP+fP) ∧
    ∃ (q : Nat → Nat) (M w : Nat),
      Canonical (orbit 196 ((k-1)-1)) q M ∧ Admissible M (columnSum q M) ∧
      M=L ∧ 5≤M ∧ nextWidth (columnSum q M) M=L ∧
      (∀ i, i<L → nextColumns (columnSum q M) M i=columnSum p L i) ∧
      DecimalDigits.carry (columnSum q M) M=0 ∧
      wordPrefix (columnSum q M) 3=[4,2,w] ∧
      4≤w ∧ w≤7 ∧ w=v/2 ∧
      SevenColumn.NoOverflow [8,4,v,columnSum p L 3]
        (wordPrefix (columnSum q M) 4) 0 0 ∧
      ∃ aQ bQ fQ : Nat,
        (aQ≤1 ∧ bQ≤1 ∧ fQ≤1 ∧
        aQ=DecimalDigits.carry (columnSum q M) 3 ∧
        bQ=DecimalDigits.carry (columnSum q M) (M-3) ∧
        fQ=DecimalDigits.carry (columnSum q M) (M-4) ∧
        [DecimalDigits.carry (columnSum q M) 0,DecimalDigits.carry (columnSum q M) 1,
         DecimalDigits.carry (columnSum q M) 2,DecimalDigits.carry (columnSum q M) 3,
         DecimalDigits.carry (columnSum q M) 4]=[0,0,0,aQ,(columnSum q M 3+aQ)/10] ∧
        [DecimalDigits.carry (columnSum q M) M,DecimalDigits.carry (columnSum q M) (M-1),
         DecimalDigits.carry (columnSum q M) (M-2),DecimalDigits.carry (columnSum q M) (M-3),
         DecimalDigits.carry (columnSum q M) (M-4)]=[0,0,0,bQ,fQ] ∧
        actualState M (columnSum q M) 1=⟨0,0,0,-1,true⟩ ∧
        actualState M (columnSum q M) 2=⟨0,0,0,-1,true⟩ ∧
        actualState M (columnSum q M) 3=⟨0,aQ,bQ,-1,true⟩ ∧
        actualState M (columnSum q M) 4=⟨0,(columnSum q M 3+aQ)/10,fQ,-1,true⟩ ∧
        aQ=(columnSum q M 2)/10 ∧ 0=(columnSum q M 2+bQ)/10 ∧
        columnSum p L 2+10*(aQ+0)=2*columnSum q M 2+bQ ∧
        bQ=(columnSum q M 3+fQ)/10 ∧
        columnSum p L 3+10*(DecimalDigits.carry (columnSum q M) 4+bQ)=
          2*columnSum q M 3+aQ+fQ) ∧
    ∃ (r : Nat → Nat) (N z : Nat),
      Canonical (orbit 196 (((k-1)-1)-1)) r N ∧ Admissible N (columnSum r N) ∧
      N=M ∧ 5≤N ∧ nextWidth (columnSum r N) N=M ∧
      (∀ i, i<M → nextColumns (columnSum r N) N i=columnSum q M i) ∧
      DecimalDigits.carry (columnSum r N) N=0 ∧
      wordPrefix (columnSum r N) 3=[2,1,z] ∧
      2≤z ∧ z≤3 ∧ z=w/2 ∧
      SevenColumn.NoOverflow [4,2,w,columnSum q M 3]
        (wordPrefix (columnSum r N) 4) 0 0 ∧
      ∃ aR bR fR : Nat,
        (aR≤1 ∧ bR≤1 ∧ fR≤1 ∧
        aR=DecimalDigits.carry (columnSum r N) 3 ∧
        bR=DecimalDigits.carry (columnSum r N) (N-3) ∧
        fR=DecimalDigits.carry (columnSum r N) (N-4) ∧
        [DecimalDigits.carry (columnSum r N) 0,DecimalDigits.carry (columnSum r N) 1,
         DecimalDigits.carry (columnSum r N) 2,DecimalDigits.carry (columnSum r N) 3,
         DecimalDigits.carry (columnSum r N) 4]=[0,0,0,aR,(columnSum r N 3+aR)/10] ∧
        [DecimalDigits.carry (columnSum r N) N,DecimalDigits.carry (columnSum r N) (N-1),
         DecimalDigits.carry (columnSum r N) (N-2),DecimalDigits.carry (columnSum r N) (N-3),
         DecimalDigits.carry (columnSum r N) (N-4)]=[0,0,0,bR,fR] ∧
        actualState N (columnSum r N) 1=⟨0,0,0,-1,true⟩ ∧
        actualState N (columnSum r N) 2=⟨0,0,0,-1,true⟩ ∧
        actualState N (columnSum r N) 3=⟨0,aR,bR,-1,true⟩ ∧
        actualState N (columnSum r N) 4=⟨0,(columnSum r N 3+aR)/10,fR,-1,true⟩ ∧
        aR=(columnSum r N 2)/10 ∧ 0=(columnSum r N 2+bR)/10 ∧
        columnSum q M 2+10*(aR+0)=2*columnSum r N 2+bR ∧
        bR=(columnSum r N 3+fR)/10 ∧
        columnSum q M 3+10*(DecimalDigits.carry (columnSum r N) 4+bR)=
          2*columnSum r N 3+aR+fR) ∧
    ∃ (s : Nat → Nat) (R : Nat),
      Canonical (orbit 196 ((((k-1)-1)-1)-1)) s R ∧ Admissible R (columnSum s R) ∧
      R=N ∧ 5≤R ∧ nextWidth (columnSum s R) R=N ∧
      (∀ i, i<N → nextColumns (columnSum s R) R i=columnSum r N i) ∧
      DecimalDigits.carry (columnSum s R) R=0 ∧
      wordPrefix (columnSum s R) 3=[1,0,11] ∧
      SevenColumn.NoOverflow [2,1,z,columnSum r N 3]
        (wordPrefix (columnSum s R) 4) 0 0 ∧
      ∃ aS bS fS : Nat,
        (aS≤1 ∧ bS≤1 ∧ fS≤1 ∧
        aS=DecimalDigits.carry (columnSum s R) 3 ∧
        bS=DecimalDigits.carry (columnSum s R) (R-3) ∧
        fS=DecimalDigits.carry (columnSum s R) (R-4) ∧
        [DecimalDigits.carry (columnSum s R) 0,DecimalDigits.carry (columnSum s R) 1,
         DecimalDigits.carry (columnSum s R) 2,DecimalDigits.carry (columnSum s R) 3,
         DecimalDigits.carry (columnSum s R) 4]=[0,0,0,aS,(columnSum s R 3+aS)/10] ∧
        [DecimalDigits.carry (columnSum s R) R,DecimalDigits.carry (columnSum s R) (R-1),
         DecimalDigits.carry (columnSum s R) (R-2),DecimalDigits.carry (columnSum s R) (R-3),
         DecimalDigits.carry (columnSum s R) (R-4)]=[0,0,1,bS,fS] ∧
        actualState R (columnSum s R) 1=⟨0,0,0,-1,true⟩ ∧
        actualState R (columnSum s R) 2=⟨0,0,1,-1,true⟩ ∧
        actualState R (columnSum s R) 3=⟨0,aS,bS,-1,true⟩ ∧
        actualState R (columnSum s R) 4=⟨0,(columnSum s R 3+aS)/10,fS,-1,true⟩ ∧
        aS=(columnSum s R 2)/10 ∧ 1=(columnSum s R 2+bS)/10 ∧
        columnSum r N 2+10*(aS+1)=2*columnSum s R 2+bS ∧
        bS=(columnSum s R 3+fS)/10 ∧
        columnSum r N 3+10*(DecimalDigits.carry (columnSum s R) 4+bS)=
          2*columnSum s R 3+aS+fS) ∧
      Canonical (orbit 196 (k-4)) s R ∧ R=W ∧
    8≤k ∧ 7≤W ∧
    4≤(k-4) ∧ 7≤R ∧ 1≤columnSum s R 3 ∧ columnSum s R 3≤11 ∧
    ∃ (e : Nat → Nat) (K : Nat),
      Canonical (orbit 196 ((k-4)-1)) e K ∧ Admissible K (columnSum e K) ∧
      K+1=R ∧ 6≤K ∧ nextWidth (columnSum e K) K=R ∧
      (∀ i, i<R → nextColumns (columnSum e K) K i=columnSum s R i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      wordPrefix (columnSum e K) 3=[10,9,1] ∧
      SevenColumn.OverflowTail [0,11,columnSum s R 3]
        (segment (columnSum e K) 1 3) 10 1 1 ∧
      ∃ g n : Nat, g≤1 ∧ n≤1 ∧
        g=DecimalDigits.carry (columnSum e K) (K-3) ∧
        n=DecimalDigits.carry (columnSum e K) (K-4) ∧
        [DecimalDigits.carry (columnSum e K) 0,DecimalDigits.carry (columnSum e K) 1,
         DecimalDigits.carry (columnSum e K) 2,DecimalDigits.carry (columnSum e K) 3,
         DecimalDigits.carry (columnSum e K) 4]=[0,1,1,0,columnSum e K 3/10] ∧
        [DecimalDigits.carry (columnSum e K) K,DecimalDigits.carry (columnSum e K) (K-1),
         DecimalDigits.carry (columnSum e K) (K-2),DecimalDigits.carry (columnSum e K) (K-3),
         DecimalDigits.carry (columnSum e K) (K-4)]=[1,0,0,g,n] ∧
        actualState K (columnSum e K) 1=⟨1,1,0,0,true⟩ ∧
        actualState K (columnSum e K) 2=⟨1,1,0,9,true⟩ ∧
        actualState K (columnSum e K) 3=⟨1,0,g,Int.ofNat (1+g),true⟩ ∧
        actualState K (columnSum e K) 4=
          ⟨1,columnSum e K 3/10,n,Int.ofNat ((columnSum e K 3+n)%10),true⟩ ∧
        DecimalDigits.carry (columnSum e K) 4=columnSum e K 3/10 ∧
        g=(columnSum e K 3+n)/10 ∧
        columnSum s R 3=columnSum e K 3%10+(1+g)%10 ∧
        (K=6 → columnSum e K 3=1 ∧ g=0 ∧ columnSum s R 3=2) ∧
        Canonical (orbit 196 (k-5)) e K ∧ K+1=W := by
  exact P196.Actual196NongrowthAdjacency.OneZeroElevenGrowingHistory.actual196_sixteen_nine_low_five_step_history k W u d hW hu hcanon hprefix

#print axioms P196.Actual196NongrowthAdjacency.OneZeroElevenGrowingHistory.actual196_one_zero_eleven_growing_history
#print axioms P196.Actual196NongrowthAdjacency.OneZeroElevenGrowingHistory.actual196_sixteen_nine_low_five_step_history
