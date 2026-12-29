import P196.Direct196Nongrowth.Earlier000FourThreeNineFourthFlat
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection OverflowCarryNormalization
open Agent107.FoldedTransducer
open _root_.Direct196Overflow.BSixteenThirteenTripleReturn (TwoOneThirteenEarlierAt)
open P196.Direct196Nongrowth.Earlier000FourThreeNineFourthFlat
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

example (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (hK : 4 ≤ K)
    (hGrow : carry q K = 1) (hThird : q 2 = 9)
    (hBack : carry q (K-3) = 0) :
    9 ≤ nextColumns q K 3 := by
  exact growing_nine_third_fourth_lower q K ha hK hGrow hThird hBack

#print axioms growing_nine_third_fourth_lower

example (t n : Nat) (d : Nat → Nat)
    (hd : Canonical (orbit 196 t) d n)
    (hp : wordPrefix (columnSum d n) 4 = [4,3,9,3]) :
    (Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 3=[4,3,7+2*1] ∧
  1<2 ∧ 6≤n ∧ 4≤t ∧ ∃ (v : Nat → Nat) (V : Nat),
    Canonical (orbit 196 (t-1)) v V ∧ Admissible V (columnSum v V) ∧
    6≤V ∧ nextWidth (columnSum v V) V=n ∧
    (∀ i,i<n → nextColumns (columnSum v V) V i=columnSum d n i) ∧
    ((V=n ∧ carry (columnSum v V) V=0 ∧
      carry (columnSum v V) 1=0 ∧ carry (columnSum v V) (V-1)=0 ∧
      carry (columnSum v V) 2=0 ∧ carry (columnSum v V) (V-2)=1 ∧
      carry (columnSum v V) (V-3)=1 ∧
      actualState V (columnSum v V) 1=⟨0,0,0,-1,true⟩ ∧
      actualState V (columnSum v V) 2=⟨0,0,1,-1,true⟩ ∧
      ((1=0 ∧ wordPrefix (columnSum v V) 3=[2,1,13] ∧
        carry (columnSum v V) 3=1 ∧
        actualState V (columnSum v V) 3=⟨0,1,1,-1,true⟩ ∧
        TwoOneThirteenEarlierAt (t-1) V 0 v) ∨
       (1=1 ∧ wordPrefix (columnSum v V) 3=[2,1,9] ∧
        carry (columnSum v V) 3=0 ∧
        actualState V (columnSum v V) 3=⟨0,0,1,-1,true⟩) ∨
       (1=1 ∧ wordPrefix (columnSum v V) 3=[2,1,14] ∧
        carry (columnSum v V) 3=1 ∧
        actualState V (columnSum v V) 3=⟨0,1,1,-1,true⟩ ∧
        TwoOneThirteenEarlierAt (t-1) V 1 v))) ∨
     (V+1=n ∧ carry (columnSum v V) V=1 ∧ 1=1 ∧
      wordPrefix (columnSum v V) 3=[13,9,9] ∧
      carry (columnSum v V) 1=1 ∧ carry (columnSum v V) (V-1)=0 ∧
      carry (columnSum v V) 2=1 ∧ carry (columnSum v V) (V-2)=0 ∧
      carry (columnSum v V) 3=1 ∧ carry (columnSum v V) (V-3)=0 ∧
      actualState V (columnSum v V) 1=⟨1,1,0,3,true⟩ ∧
      actualState V (columnSum v V) 2=⟨1,1,0,9,true⟩ ∧
      actualState V (columnSum v V) 3=⟨1,1,0,9,true⟩))) ∧
    ∃ v V, (Canonical (orbit 196 (t-1)) v V ∧ Admissible V (columnSum v V) ∧
    6≤V ∧ nextWidth (columnSum v V) V=n ∧
    (∀ i,i<n → nextColumns (columnSum v V) V i=columnSum d n i) ∧
    ((V=n ∧ carry (columnSum v V) V=0 ∧
      carry (columnSum v V) 1=0 ∧ carry (columnSum v V) (V-1)=0 ∧
      carry (columnSum v V) 2=0 ∧ carry (columnSum v V) (V-2)=1 ∧
      carry (columnSum v V) (V-3)=1 ∧
      actualState V (columnSum v V) 1=⟨0,0,0,-1,true⟩ ∧
      actualState V (columnSum v V) 2=⟨0,0,1,-1,true⟩ ∧
      ((1=0 ∧ wordPrefix (columnSum v V) 3=[2,1,13] ∧
        carry (columnSum v V) 3=1 ∧
        actualState V (columnSum v V) 3=⟨0,1,1,-1,true⟩ ∧
        TwoOneThirteenEarlierAt (t-1) V 0 v) ∨
       (1=1 ∧ wordPrefix (columnSum v V) 3=[2,1,9] ∧
        carry (columnSum v V) 3=0 ∧
        actualState V (columnSum v V) 3=⟨0,0,1,-1,true⟩) ∨
       (1=1 ∧ wordPrefix (columnSum v V) 3=[2,1,14] ∧
        carry (columnSum v V) 3=1 ∧
        actualState V (columnSum v V) 3=⟨0,1,1,-1,true⟩ ∧
        TwoOneThirteenEarlierAt (t-1) V 1 v))) ∨
     (V+1=n ∧ carry (columnSum v V) V=1 ∧ 1=1 ∧
      wordPrefix (columnSum v V) 3=[13,9,9] ∧
      carry (columnSum v V) 1=1 ∧ carry (columnSum v V) (V-1)=0 ∧
      carry (columnSum v V) 2=1 ∧ carry (columnSum v V) (V-2)=0 ∧
      carry (columnSum v V) 3=1 ∧ carry (columnSum v V) (V-3)=0 ∧
      actualState V (columnSum v V) 1=⟨1,1,0,3,true⟩ ∧
      actualState V (columnSum v V) 2=⟨1,1,0,9,true⟩ ∧
      actualState V (columnSum v V) 3=⟨1,1,0,9,true⟩))) ∧
      V = n ∧ carry (columnSum v V) V = 0 := by
  exact actual_four_three_nine_fourth_three_flat t n d hd hp

#print axioms actual_four_three_nine_fourth_three_flat
