import P196.OriginalMotifScalarPrefixStrip

open Agent107.FoldedTransducer
open P196.OriginalForwardImage P196.OriginalMotifCertificate
set_option autoImplicit false
set_option Elab.async false

example : ∀ {q : Nat} {xs ys : List Nat} {s : State}
    (hq : q = 6 ∨ q = 12)
    (hp : PairPath (initial 0) (xs ++ [q]) (ys ++ [18-q]) s)
    (hloop : PairPath s [q] [18-q] s) (hne : xs ≠ []),
    PairPath (initial 0) xs ys s :=
  @P196.OriginalMotifScalarPrefixStrip.scalar_flat_prefix_strip

example : ∀ {q : Nat} {xs ys : List Nat} {s : State}
    (hq : q = 6 ∨ q = 12)
    (hp : PairPath (initial 1) ((xs ++ [q]) ++ [q])
      (ys ++ [18-q]) s)
    (hloop : PairPath s [q] [18-q] s),
    PairPath (initial 1) (xs ++ [q]) ys s :=
  @P196.OriginalMotifScalarPrefixStrip.scalar_growth_prefix_strip

example : ∀ {a b : Frame} (e : MotifEdge a b)
    (q : Nat) (hq : q = 6 ∨ q = 12) (hm : a.motif = [q])
    (xs ys : List Nat) (ha : a.left = xs ++ [q])
    (hb : b.left = ys ++ [18-q])
    (hbridge : e.bridge = []) (hleft : e.leftAdded = 0)
    (hroom : xs ≠ [])
    (hGrowth : e.overflow = 1 → ∃ zs : List Nat, xs = zs ++ [q]),
    ∃ e' : MotifEdge
        (⟨xs, a.motif, a.right, a.center⟩ : Frame)
        (⟨ys, b.motif, b.right, b.center⟩ : Frame),
      e'.overflow = e.overflow ∧ e'.port = e.port ∧
      e'.finish = e.finish ∧ e'.outMotif = e.outMotif ∧
      e'.outRight = e.outRight ∧ e'.bridge = e.bridge ∧
      e'.added = e.added ∧ e'.leftAdded = e.leftAdded ∧
      e'.rightAdded = e.rightAdded :=
  @P196.OriginalMotifScalarPrefixStrip.scalar_edge_prefix_strip

example : ∀ (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0)
    (hscalar : ∀ j, j ≤ p → (f j).motif = [6] ∨ (f j).motif = [12])
    (hLast : ∀ j, j ≤ p →
      (f j).left = (f j).left.dropLast ++ (f j).motif)
    (hRoom : ∀ j, j < p → (f j).left.dropLast ≠ [])
    (hGrowth : ∀ j (hj : j < p), (e j hj).overflow = 1 →
      ∃ xs : List Nat, (f j).left.dropLast = xs ++ (f j).motif),
    ∃ (g : Nat → Frame)
      (v : ∀ j, j < p → MotifEdge (g j) (g (j+1))),
      g p = g 0 ∧
      (∀ j, g j =
        (⟨(f j).left.dropLast, (f j).motif, (f j).right,
          (f j).center⟩ : Frame)) ∧
      (g 0).left.length < (f 0).left.length ∧
      ∀ j (hj : j < p),
        (v j hj).overflow = (e j hj).overflow ∧
        (v j hj).port = (e j hj).port ∧
        (v j hj).finish = (e j hj).finish ∧
        (v j hj).outMotif = (e j hj).outMotif ∧
        (v j hj).outRight = (e j hj).outRight ∧
        (v j hj).bridge = (e j hj).bridge ∧
        (v j hj).added = (e j hj).added ∧
        (v j hj).leftAdded = (e j hj).leftAdded ∧
        (v j hj).rightAdded = (e j hj).rightAdded :=
  @P196.OriginalMotifScalarPrefixStrip.returned_scalar_prefix_strip

example : ∀ {q r : Nat} {xs ys : List Nat} {s : State}
    (hq : q = 6 ∨ q = 12) (hr : r ≠ q)
    (hp : PairPath (initial 1) ((xs ++ [r]) ++ [q])
      (ys ++ [18-q]) s)
    (hloop : PairPath s [q] [18-q] s),
    ∃ v : State,
      PairPath (initial 1) (xs ++ [r]) ys v ∧
      Transition v q s ∧
      ((q = 6 ∧ r = 15 ∧ v = (⟨1,1,0,5,true⟩ : State)) ∨
       (q = 12 ∧ r = 3 ∧ v = (⟨1,0,1,4,true⟩ : State))) :=
  @P196.OriginalMotifScalarPrefixStrip.scalar_growth_single_stock_boundary

#print axioms P196.OriginalMotifScalarPrefixStrip.scalar_flat_prefix_strip
#print axioms P196.OriginalMotifScalarPrefixStrip.scalar_growth_prefix_strip
#print axioms P196.OriginalMotifScalarPrefixStrip.scalar_edge_prefix_strip
#print axioms P196.OriginalMotifScalarPrefixStrip.returned_scalar_prefix_strip
#print axioms P196.OriginalMotifScalarPrefixStrip.scalar_growth_single_stock_boundary
