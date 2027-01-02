import P196.OriginalMotifScalarTenPortDecode
open P196.OriginalMotifScalarTenPortDecode
open P196.OriginalMotifScalarTenGraph
open P196.OriginalMotifScalarTenCalendar

set_option autoImplicit false
example (m n : Nat) : graphSlots m n=slots m n :=
  graphSlots_eq m n
#print axioms graphSlots_eq
example (m : Nat) : graphBase m=10^(slots m 10) :=
  graphBase_eq m
#print axioms graphBase_eq
example (m : Nat) (l h d : Nat → Nat) :
    graphPort m l h d=port10 m l h d :=
  graphPort_eq m l h d
#print axioms graphPort_eq
example (m : Nat) (f : Nat → Nat) (n : Nat)
    (h : ∀ t, t<n → f t<10) :
    delayCode m f n<10^(slots m n) :=
  delayCode_bound m f n h
#print axioms delayCode_bound
example (m : Nat) (f : Nat → Nat) (n t : Nat)
    (h : ∀ j, j<n → f j<10)
    (ht : t<n) (hg : bit10 m t=1) :
    delayCode m f n/10^(slots m t)%10=f t :=
  delayCode_digit m f n t h ht hg
#print axioms delayCode_digit
example (m : Nat) (l h d : Nat → Nat)
    (hl : ∀ t, t<10 → l t≤1)
    (hh : ∀ t, t<10 → h t≤1)
    (hd : ∀ t, t<10 → d t<10) :
    let s := port10 m l h d
    (∀ t, t<10 →
      (s/graphBase m/1024)/2^t%2=l t ∧
      (s/graphBase m%1024)/2^t%2=h t) ∧
    (∀ t, t<10 → bit10 m t=1 →
      (s%graphBase m)/10^(graphSlots m t)%10=d t) :=
  port10_decode m l h d hl hh hd
#print axioms port10_decode
example (m : Nat) (a b : Nat → Nat) (n : Nat)
    (h : ∀ t, t<n → bit10 m t=1 → a t=b t) :
    delayCode m a n=delayCode m b n :=
  delayCode_growth_congr m a b n h
#print axioms delayCode_growth_congr
