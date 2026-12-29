import P196.Direct196Nongrowth.Earlier000FourThreeSixFiveFlat
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection OverflowCarryNormalization
open SevenColumn (NoOverflow)
open Agent107.FoldedTransducer
open _root_.Direct196Overflow.BSixteenThirteenTripleReturn (OneZeroSixteenEarlierAt)
open P196.Direct196Nongrowth.Earlier000FourThreeSixFiveFlat
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

example (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (hK : 5 ≤ K)
    (hZero : carry q K = 0)
    (hp : ((wordPrefix (nextColumns q K) 5) = [4,3,6,18,11] ∨ (wordPrefix (nextColumns q K) 5) = [4,3,6,18,14])) :
    (wordPrefix q 3 = [2,1,13] ∧
  carry q 1 = 0 ∧ carry q (K-1) = 0 ∧
  carry q 2 = 0 ∧ carry q (K-2) = 1 ∧
  carry q 3 = 1 ∧ carry q (K-3) = 0 ∧
  carry q 4 = 0 ∧ carry q (K-4) = 1 ∧ carry q 5 = 1 ∧
  (((wordPrefix (nextColumns q K) 5) = [4,3,6,18,11] ∧ wordPrefix q 5 = [2,1,13,8,15] ∧
      carry q (K-5) = 1) ∨
   ((wordPrefix (nextColumns q K) 5) = [4,3,6,18,14] ∧ wordPrefix q 5 = [2,1,13,8,17] ∧
      carry q (K-5) = 0))) := by
  exact nongrowing_four_three_six_five_ports q K ha hK hZero hp

#print axioms nongrowing_four_three_six_five_ports

example (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : ((wordPrefix (columnSum d L) 5) = [4,3,6,18,11] ∨ (wordPrefix (columnSum d L) 5) = [4,3,6,18,14])) :
    ∃ e K,
      (Canonical (orbit 196 (t-1)) e K ∧ Admissible K (columnSum e K) ∧
      K=L ∧ 5≤K ∧ nextWidth (columnSum e K) K=L ∧
      (∀ i,i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      carry (columnSum e K) K=0 ∧ wordPrefix (columnSum e K) 3=[2,1,13] ∧
      carry (columnSum e K) 1=0 ∧ carry (columnSum e K) (K-1)=0 ∧
      carry (columnSum e K) 2=0 ∧ carry (columnSum e K) (K-2)=1 ∧
      carry (columnSum e K) 3=1 ∧ carry (columnSum e K) (K-3)=0 ∧
      actualState K (columnSum e K) 1=⟨0,0,0,-1,true⟩ ∧
      actualState K (columnSum e K) 2=⟨0,0,1,-1,true⟩ ∧
      actualState K (columnSum e K) 3=⟨0,1,0,-1,true⟩) ∧
      NoOverflow (wordPrefix (columnSum d L) 5) (wordPrefix (columnSum e K) 5) 0 0 ∧
      (wordPrefix (columnSum e K) 3 = [2,1,13] ∧
  carry (columnSum e K) 1 = 0 ∧ carry (columnSum e K) (K-1) = 0 ∧
  carry (columnSum e K) 2 = 0 ∧ carry (columnSum e K) (K-2) = 1 ∧
  carry (columnSum e K) 3 = 1 ∧ carry (columnSum e K) (K-3) = 0 ∧
  carry (columnSum e K) 4 = 0 ∧ carry (columnSum e K) (K-4) = 1 ∧ carry (columnSum e K) 5 = 1 ∧
  (((wordPrefix (columnSum d L) 5) = [4,3,6,18,11] ∧ wordPrefix (columnSum e K) 5 = [2,1,13,8,15] ∧
      carry (columnSum e K) (K-5) = 1) ∨
   ((wordPrefix (columnSum d L) 5) = [4,3,6,18,14] ∧ wordPrefix (columnSum e K) 5 = [2,1,13,8,17] ∧
      carry (columnSum e K) (K-5) = 0))) ∧
      (Canonical (orbit 196 (t-1)) e K ∧ wordPrefix (columnSum e K) 3=[2,1,13+0] ∧
  0<2 ∧ 6≤K ∧ 4≤(t-1) ∧ ∃ (r : Nat → Nat) (R : Nat),
    Canonical (orbit 196 ((t-1)-1)) r R ∧ Admissible R (columnSum r R) ∧
    5≤R ∧ nextWidth (columnSum r R) R=K ∧
    (∀ i,i<K → nextColumns (columnSum r R) R i=columnSum e K i) ∧
    ((R+1=K ∧ carry (columnSum r R) R=1 ∧ ∃ c : Nat,c<2 ∧
      wordPrefix (columnSum r R) 3=[11,9,3+0] ∧
      carry (columnSum r R) 1=1 ∧ carry (columnSum r R) (R-1)=0 ∧
      carry (columnSum r R) 2=1 ∧ carry (columnSum r R) (R-2)=0 ∧
      carry (columnSum r R) 3=0 ∧ carry (columnSum r R) (R-3)=c ∧
      SevenColumn.carry (3+0) c=0 ∧
      actualState R (columnSum r R) 1=⟨1,1,0,1,true⟩ ∧
      actualState R (columnSum r R) 2=⟨1,1,0,9,true⟩ ∧
      actualState R (columnSum r R) 3=⟨1,0,c,Int.ofNat ((3+0+c)%10),true⟩) ∨
     (R=K ∧ carry (columnSum r R) R=0 ∧
      wordPrefix (columnSum r R) 3=[1,0,16+0] ∧
      carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=0 ∧
      carry (columnSum r R) 2=0 ∧ carry (columnSum r R) (R-2)=1 ∧
      carry (columnSum r R) 3=1 ∧ carry (columnSum r R) (R-3)=1-0 ∧
      actualState R (columnSum r R) 1=⟨0,0,0,-1,true⟩ ∧
      actualState R (columnSum r R) 2=⟨0,0,1,-1,true⟩ ∧
      actualState R (columnSum r R) 3=⟨0,1,1-0,-1,true⟩ ∧
      OneZeroSixteenEarlierAt ((t-1)-1) R 0 r))) := by
  exact actual_four_three_six_five_flat_predecessor t L d hL hd hp

#print axioms actual_four_three_six_five_flat_predecessor
