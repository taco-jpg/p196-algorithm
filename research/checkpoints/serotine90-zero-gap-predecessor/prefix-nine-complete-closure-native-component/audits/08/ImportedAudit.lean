import P196.Direct196Nongrowth.GroupThreeEightPrefixBackZeroFuture
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example : ∀ (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 5≤L)
    (hp : [q 0,q 1,q 2,q 3,q 4]=[11,2,7,16,17]), let N := L+1
    let s := nextColumns q L
    let t := nextColumns s N
    let w := nextColumns t N
    carry q L=1 ∧ nextWidth q L=N ∧ Admissible N s ∧
    carry s N=0 ∧ nextWidth s N=N ∧ Admissible N t ∧
    carry t N=0 ∧ nextWidth t N=N ∧ Admissible N w ∧
    carry w N=0 ∧ nextWidth w N=N ∧
    [s 0,s 1,s 2,s 3,s 4]=[2,4,9,14,15] ∧
    [t 0,t 1,t 2,t 3]=[4,9,9,9] ∧ (11≤t 4 ∧ t 4≤12) ∧
    [w 0,w 1,w 2,w 3]=[9,9,9,9] ∧ w 4≤5 := @P196.Direct196Nongrowth.GroupThreeEightPrefixBackZeroFuture.q_five_prefix_three_nongrowth

#print axioms P196.Direct196Nongrowth.GroupThreeEightPrefixBackZeroFuture.q_five_prefix_three_nongrowth

example : ∀ (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 6≤L)
    (hp : [q 0,q 1,q 2,q 3,q 4,q 5]=[11,2,7,16,17,14]), let N := L+1
    let s := nextColumns q L
    let t := nextColumns s N
    let w := nextColumns t N
    carry q L=1 ∧ nextWidth q L=N ∧ Admissible N s ∧
    carry s N=0 ∧ nextWidth s N=N ∧ Admissible N t ∧
    carry t N=0 ∧ nextWidth t N=N ∧ Admissible N w ∧
    carry w N=0 ∧ nextWidth w N=N ∧
    [s 0,s 1,s 2,s 3,s 4]=[2,4,9,14,15] ∧
    [t 0,t 1,t 2,t 3]=[4,9,9,9] ∧ (11≤t 4 ∧ t 4≤12) ∧
    [w 0,w 1,w 2,w 3]=[9,9,9,9] ∧ w 4≤5 ∧ s 5=13 := @P196.Direct196Nongrowth.GroupThreeEightPrefixBackZeroFuture.q_fourteen_prefix_three_nongrowth

#print axioms P196.Direct196Nongrowth.GroupThreeEightPrefixBackZeroFuture.q_fourteen_prefix_three_nongrowth

example : ∀ (f : Nat → Nat) (L : Nat) (hf : Admissible L f) (hL : 8≤L)
    (hp : [f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 7]=[18,16,13,5,17,6,9,9])
    (hBack6 : backCarry f L 6=0), (iterPairs f L 6).1=L+3 ∧
    Admissible (L+3) (iterPairs f L 6).2 ∧
    [(iterPairs f L 6).2 0,(iterPairs f L 6).2 1,(iterPairs f L 6).2 2,
      (iterPairs f L 6).2 3,(iterPairs f L 6).2 4,(iterPairs f L 6).2 5]=[11,2,7,16,17,14] ∧
    (iterPairs f L 7).1=L+4 ∧
    Admissible (L+4) (iterPairs f L 7).2 ∧
    carry (iterPairs f L 7).2 (L+4)=0 ∧
    carry (nextColumns (iterPairs f L 7).2 (L+4)) (L+4)=0 ∧
    carry (nextColumns (nextColumns (iterPairs f L 7).2 (L+4)) (L+4)) (L+4)=0 ∧
    (iterPairs f L 7).2 5=13 := @P196.Direct196Nongrowth.GroupThreeEightPrefixBackZeroFuture.eight_prefix_back_zero_future

#print axioms P196.Direct196Nongrowth.GroupThreeEightPrefixBackZeroFuture.eight_prefix_back_zero_future
