import P196Research82.BWideCThreeZeroZeroZeroHistoryCut

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection

example
    (s W : Nat) (v p q r a z : Nat → Nat) (b c d H : Nat)
    (hW : 6≤W)
    (hRows :
      Canonical (orbit 196 (s-1)) p W ∧
      carry (columnSum p W) W=0 ∧
      nextWidth (columnSum p W) W=W ∧
      wordPrefix (columnSum p W) 4=[5,2,3,10] ∧
      wordPrefix (carry (columnSum p W)) 5=[0,0,0,0,1] ∧
      wordPrefix (fun i => carry (columnSum p W) (W-i)) 5=[0,0,0,1,0] ∧
      (∀ i, i<W → output (columnSum p W) i=v i) ∧
      (∀ i, i<W → nextColumns (columnSum p W) W i=columnSum v W i) ∧
      Canonical (orbit 196 (s-2)) q W ∧
      carry (columnSum q W) W=0 ∧
      nextWidth (columnSum q W) W=W ∧
      wordPrefix (columnSum q W) 4=[2,11,1,5] ∧
      wordPrefix (carry (columnSum q W)) 5=[0,0,1,0,0] ∧
      wordPrefix (fun i => carry (columnSum q W) (W-i)) 5=[0,1,0,0,0] ∧
      (∀ i, i<W → output (columnSum q W) i=p i) ∧
      (∀ i, i<W → nextColumns (columnSum q W) W i=columnSum p W i) ∧
      Canonical (orbit 196 (s-3)) r W ∧
      carry (columnSum r W) W=0 ∧
      nextWidth (columnSum r W) W=W ∧
      wordPrefix (columnSum r W) 4=[1,5,10,12] ∧
      wordPrefix (carry (columnSum r W)) 5=[0,0,0,1,1] ∧
      wordPrefix (fun i => carry (columnSum r W) (W-i)) 5=[0,0,1,1,0] ∧
      (∀ i, i<W → output (columnSum r W) i=q i) ∧
      (∀ i, i<W → nextColumns (columnSum r W) W i=columnSum q W i) ∧
      Canonical (orbit 196 (s-4)) a (W-1) ∧
      carry (columnSum a (W-1)) (W-1)=1 ∧
      nextWidth (columnSum a (W-1)) (W-1)=W ∧
      wordPrefix (columnSum a (W-1)) 4=[10,4+9*b,6+9*c,6+9*d] ∧
      wordPrefix (carry (columnSum a (W-1))) 5=[0,1,b,c,d] ∧
      wordPrefix (fun i => carry (columnSum a (W-1)) ((W-1)-i)) 5=[1,b,c,d,H] ∧
      (∀ i, i<W → extended (columnSum a (W-1)) (W-1) i=r i) ∧
      (∀ i, i<W → nextColumns (columnSum a (W-1)) (W-1) i=columnSum r W i) ∧
      b≤1 ∧
      c≤1 ∧
      d≤1 ∧
      H≤1 ∧
      ((Canonical (orbit 196 (s-5)) z (W-1) ∧
        carry (columnSum z (W-1)) (W-1)=0 ∧
        nextWidth (columnSum z (W-1)) (W-1)=(W-1) ∧
        wordPrefix (columnSum z (W-1)) 4=[5,2+4*b,3+10*b+4*c,3-b+10*c+4*d+b*d] ∧
        wordPrefix (carry (columnSum z (W-1))) 5=[0,0,0,b,c] ∧
        wordPrefix (fun i => carry (columnSum z (W-1)) ((W-1)-i)) 5=[0,0,b,c,b+d-2*b*d] ∧
        (∀ i, i<(W-1) → output (columnSum z (W-1)) i=a i) ∧
        (∀ i, i<(W-1) → nextColumns (columnSum z (W-1)) (W-1) i=columnSum a (W-1) i)) ∨
       (b=0 ∧ c=0 ∧ d=0 ∧ ∃ e f J : Nat,
        e≤1 ∧
        f≤1 ∧
        J≤1 ∧
        Canonical (orbit 196 (s-5)) z (W-2) ∧
        carry (columnSum z (W-2)) (W-2)=1 ∧
        nextWidth (columnSum z (W-2)) (W-2)=(W-1) ∧
        wordPrefix (columnSum z (W-2)) 4=[9,14,1+9*e,5+9*f] ∧
        wordPrefix (carry (columnSum z (W-2))) 5=[0,0,1,e,f] ∧
        wordPrefix (fun i => carry (columnSum z (W-2)) ((W-2)-i)) 5=[1,1,e,f,J] ∧
        (∀ i, i<(W-1) → extended (columnSum z (W-2)) (W-2) i=a i) ∧
        (∀ i, i<(W-1) → nextColumns (columnSum z (W-2)) (W-2) i=columnSum a (W-1) i) ∧
        (e=1 ∨ f=1)))) : False :=
  P196Research82.BWideCThreeZeroZeroZeroHistoryCut.supplied_zero_zero_zero_history_false s W v p q r a z b c d H hW hRows

example
    (t W : Nat) (v p q r a z : Nat → Nat) (b c d H : Nat)
    (ht : 110≤t)
    (hRows :
      Canonical (orbit 196 (t-18)) p W ∧
      carry (columnSum p W) W=0 ∧
      nextWidth (columnSum p W) W=W ∧
      wordPrefix (columnSum p W) 4=[5,2,3,10] ∧
      wordPrefix (carry (columnSum p W)) 5=[0,0,0,0,1] ∧
      wordPrefix (fun i => carry (columnSum p W) (W-i)) 5=[0,0,0,1,0] ∧
      (∀ i, i<W → output (columnSum p W) i=v i) ∧
      (∀ i, i<W → nextColumns (columnSum p W) W i=columnSum v W i) ∧
      Canonical (orbit 196 (t-19)) q W ∧
      carry (columnSum q W) W=0 ∧
      nextWidth (columnSum q W) W=W ∧
      wordPrefix (columnSum q W) 4=[2,11,1,5] ∧
      wordPrefix (carry (columnSum q W)) 5=[0,0,1,0,0] ∧
      wordPrefix (fun i => carry (columnSum q W) (W-i)) 5=[0,1,0,0,0] ∧
      (∀ i, i<W → output (columnSum q W) i=p i) ∧
      (∀ i, i<W → nextColumns (columnSum q W) W i=columnSum p W i) ∧
      Canonical (orbit 196 (t-20)) r W ∧
      carry (columnSum r W) W=0 ∧
      nextWidth (columnSum r W) W=W ∧
      wordPrefix (columnSum r W) 4=[1,5,10,12] ∧
      wordPrefix (carry (columnSum r W)) 5=[0,0,0,1,1] ∧
      wordPrefix (fun i => carry (columnSum r W) (W-i)) 5=[0,0,1,1,0] ∧
      (∀ i, i<W → output (columnSum r W) i=q i) ∧
      (∀ i, i<W → nextColumns (columnSum r W) W i=columnSum q W i) ∧
      Canonical (orbit 196 (t-21)) a (W-1) ∧
      carry (columnSum a (W-1)) (W-1)=1 ∧
      nextWidth (columnSum a (W-1)) (W-1)=W ∧
      wordPrefix (columnSum a (W-1)) 4=[10,4+9*b,6+9*c,6+9*d] ∧
      wordPrefix (carry (columnSum a (W-1))) 5=[0,1,b,c,d] ∧
      wordPrefix (fun i => carry (columnSum a (W-1)) ((W-1)-i)) 5=[1,b,c,d,H] ∧
      (∀ i, i<W → extended (columnSum a (W-1)) (W-1) i=r i) ∧
      (∀ i, i<W → nextColumns (columnSum a (W-1)) (W-1) i=columnSum r W i) ∧
      b≤1 ∧
      c≤1 ∧
      d≤1 ∧
      H≤1 ∧
      ((Canonical (orbit 196 (t-22)) z (W-1) ∧
        carry (columnSum z (W-1)) (W-1)=0 ∧
        nextWidth (columnSum z (W-1)) (W-1)=(W-1) ∧
        wordPrefix (columnSum z (W-1)) 4=[5,2+4*b,3+10*b+4*c,3-b+10*c+4*d+b*d] ∧
        wordPrefix (carry (columnSum z (W-1))) 5=[0,0,0,b,c] ∧
        wordPrefix (fun i => carry (columnSum z (W-1)) ((W-1)-i)) 5=[0,0,b,c,b+d-2*b*d] ∧
        (∀ i, i<(W-1) → output (columnSum z (W-1)) i=a i) ∧
        (∀ i, i<(W-1) → nextColumns (columnSum z (W-1)) (W-1) i=columnSum a (W-1) i)) ∨
       (b=0 ∧ c=0 ∧ d=0 ∧ ∃ e f J : Nat,
        e≤1 ∧
        f≤1 ∧
        J≤1 ∧
        Canonical (orbit 196 (t-22)) z (W-2) ∧
        carry (columnSum z (W-2)) (W-2)=1 ∧
        nextWidth (columnSum z (W-2)) (W-2)=(W-1) ∧
        wordPrefix (columnSum z (W-2)) 4=[9,14,1+9*e,5+9*f] ∧
        wordPrefix (carry (columnSum z (W-2))) 5=[0,0,1,e,f] ∧
        wordPrefix (fun i => carry (columnSum z (W-2)) ((W-2)-i)) 5=[1,1,e,f,J] ∧
        (∀ i, i<(W-1) → extended (columnSum z (W-2)) (W-2) i=a i) ∧
        (∀ i, i<(W-1) → nextColumns (columnSum z (W-2)) (W-2) i=columnSum a (W-1) i) ∧
        (e=1 ∨ f=1)))) : False :=
  P196Research82.BWideCThreeZeroZeroZeroHistoryCut.late_supplied_zero_zero_zero_history_false t W v p q r a z b c d H ht hRows

#print axioms P196Research82.BWideCThreeZeroZeroZeroHistoryCut.supplied_zero_zero_zero_history_false
#print axioms P196Research82.BWideCThreeZeroZeroZeroHistoryCut.late_supplied_zero_zero_zero_history_false
