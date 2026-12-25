import P196.PrefixTruncation.Truncation

/-!
Full intended-type audit for restoration of the unchanged original module.
Original source blob: 1c3e02d471787cf8fa7e39ff66cf88d12e4a3cd5.
These five endpoints are existing results; this gate adds no mathematics.
-/

open SevenColumn SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000
set_option maxHeartbeats 1000000

#check (PrefixTruncation.noOverflow_take :
  ∀ {p s : List Nat} {x y : Nat}
    (_h : NoOverflow p s x y) (k : Nat),
    NoOverflow (p.take k) (s.take k) x y)

#check (PrefixTruncation.overflowTail_take :
  ∀ {p s : List Nat} {a x y : Nat}
    (_h : OverflowTail p s a x y) (k : Nat),
    OverflowTail (p.take k) (s.take k) a x y)

#check (PrefixTruncation.longCompatible_take :
  ∀ {p s : List Nat} (_h : LongCompatible p s)
    {k : Nat} (_hk : 0 < k),
    LongCompatible (p.take k) (s.take k))

#check (PrefixTruncation.prefixPredecessors_take :
  ∀ {p s : List Nat} (_h : s ∈ prefixPredecessors p)
    {k : Nat} (_hk : 0 < k),
    s.take k ∈ prefixPredecessors (p.take k))

#check (PrefixTruncation.backPath_take :
  ∀ {n : Nat} {p z : List Nat}
    (_h : BackPath (fun p s => s ∈ prefixPredecessors p) n p z)
    {k : Nat} (_hk : 0 < k),
    BackPath (fun p s => s ∈ prefixPredecessors p) n (p.take k) (z.take k))

#print axioms PrefixTruncation.noOverflow_take
#print axioms PrefixTruncation.overflowTail_take
#print axioms PrefixTruncation.longCompatible_take
#print axioms PrefixTruncation.prefixPredecessors_take
#print axioms PrefixTruncation.backPath_take
