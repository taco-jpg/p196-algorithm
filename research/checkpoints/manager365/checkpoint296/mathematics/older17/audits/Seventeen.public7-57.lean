import P196.Direct196Nongrowth.TwoEntryActualSeventeenAncestry

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntrySeventeenBackwardCore
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
set_option autoImplicit false
set_option Elab.async false

example (M : Nat) (r : Nat → Nat) :
    Direct196Nongrowth.TwoEntrySeventeenBackwardCore.Forced11922Ports M r ↔
    (  r 0 = 1 ∧ r 1 = 10 ∧ r 2 = 9 ∧ r 3 = 2 ∧ r 4 = 2 ∧
  carry r 1 = 0 ∧ carry r 2 = 1 ∧ carry r 3 = 1 ∧
  carry r 4 = 0 ∧ carry r 5 = 0 ∧
  carry r (M - 1) = 1 ∧ carry r (M - 2) = 0 ∧
  carry r (M - 3) = 0 ∧ carry r (M - 4) = 0 ∧ carry r (M - 5) = 0) := Iff.rfl

#print axioms Direct196Nongrowth.TwoEntrySeventeenBackwardCore.Forced11922Ports

example (L : Nat) (a : Nat → Nat) :
    Direct196Nongrowth.TwoEntrySeventeenBackwardCore.Growing1018Ports L a ↔
    (  a 0 = 10 ∧ a 1 = 18 ∧
  carry a 1 = 1 ∧ carry a 2 = 1 ∧ carry a (L - 1) = 1 ∧
  ((a 2 = 0 ∧ carry a 3 = 0 ∧ carry a (L - 2) = 0 ∧
      ((a 3 = 2 ∧ carry a 4 = 0 ∧ carry a (L - 3) = 0 ∧
          a 4 = 0 ∧ carry a 5 = 0 ∧ carry a (L - 4) = 0) ∨
       (a 3 = 11 ∧ carry a 4 = 1 ∧ carry a (L - 3) = 1 ∧
          ((a 4 = 0 ∧ carry a 5 = 0 ∧ carry a (L - 4) = 0) ∨
           (a 4 = 9 ∧ carry a 5 = 1 ∧ carry a (L - 4) = 1 ∧
             carry a (L - 5) = 1))))) ∨
    (a 2 = 9 ∧ carry a 3 = 1 ∧ carry a (L - 2) = 1 ∧
      carry a (L - 3) = 1 ∧ a 3 = 11 ∧ carry a 4 = 1 ∧
      ((a 4 = 0 ∧ carry a 5 = 0 ∧ carry a (L - 4) = 0) ∨
       (a 4 = 9 ∧ carry a 5 = 1 ∧ carry a (L - 4) = 1 ∧
         carry a (L - 5) = 1))))) := Iff.rfl

#print axioms Direct196Nongrowth.TwoEntrySeventeenBackwardCore.Growing1018Ports

example
    (L : Nat) (u v q : Nat → Nat)
    (hu : Admissible L u) (hv : Admissible L v)
    (cu : carry u L = 0) (cv : carry v L = 0)
    (uv : ∀ i, i < L → nextColumns u L i = v i)
    (vq : ∀ i, i < L → nextColumns v L i = q i)
    (hL : 5 ≤ L)
    (ul : carry u 3 = 0) (ub : carry u (L - 3) = 0)
    (vl : carry v 3 = 1) (vb : carry v (L - 3) = 1)
    (q3 : q 3 = 1) (q4 : q 4 = 17) :
    v 3 = 10 ∧ carry v 4 = 1 ∧ carry v (L - 4) = 0 ∧
    v 4 = 8 ∧ carry v 5 = 0 ∧ carry v (L - 5) = 0 ∧
    u 3 = 5 ∧ carry u 4 = 0 ∧ carry u (L - 4) = 0 ∧
    u 4 = 4 ∧ carry u 5 = 0 ∧ carry u (L - 5) = 0 :=
  Direct196Nongrowth.TwoEntrySeventeenBackwardCore.retained_ng_maps_force_30954_tail L u v q hu hv cu cv uv vq hL ul ub vl vb q3 q4

#print axioms Direct196Nongrowth.TwoEntrySeventeenBackwardCore.retained_ng_maps_force_30954_tail

example
    (L M N : Nat) (a r u : Nat → Nat)
    (ha : Admissible L a) (hr : Admissible M r)
    (hAr : nextWidth a L = M) (hRu : nextWidth r M = N)
    (mapAr : ∀ i, i < M → nextColumns a L i = r i)
    (mapRu : ∀ i, i < N → nextColumns r M i = u i)
    (hN : 6 ≤ N)
    (u0 : u 0 = 3) (u1 : u 1 = 0) (u2 : u 2 = 9)
    (u3 : u 3 = 5) (u4 : u 4 = 4) :
    carry r M = 0 ∧ M = N ∧ carry a L = 1 ∧ L + 1 = M ∧
      Forced11922Ports M r ∧ Growing1018Ports L a :=
  Direct196Nongrowth.TwoEntrySeventeenBackwardCore.two_incoming_three_zero_nine_five_four L M N a r u ha hr hAr hRu mapAr mapRu hN u0 u1 u2 u3 u4

#print axioms Direct196Nongrowth.TwoEntrySeventeenBackwardCore.two_incoming_three_zero_nine_five_four

example (tau H : Nat) (d : Nat → Nat) :
    Direct196Nongrowth.TwoEntryActualSeventeenAncestry.Actual12117117Ancestry tau H d ↔
    (Actual12117Ancestry tau H d ∧
  columnSum d H 3 = 1 ∧ columnSum d H 4 = 17 ∧
  ∃ v V, Canonical (orbit 196 (tau - 1)) v V ∧
    step (orbit 196 (tau - 1)) = orbit 196 tau ∧
    SameIncomingDigits v d V H ∧
    SixZeroEighteenPorts (columnSum v V) V H ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum v V) 3) ∧
    TwelveOneSeventeenDigits d H ∧
    ∃ u U, Canonical (orbit 196 (tau - 2)) u U ∧
      step (orbit 196 (tau - 2)) = orbit 196 (tau - 1) ∧
      SameIncomingDigits u v U V ∧
      ThreeZeroNinePorts (columnSum u U) U V ∧
      Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum u U) 3) ∧
      SixZeroEighteenDigits v V ∧
      H = V ∧ V = U ∧ 6 ≤ U ∧
      columnSum v V 3 = 10 ∧ carry (columnSum v V) 4 = 1 ∧
      carry (columnSum v V) (V - 4) = 0 ∧
      columnSum v V 4 = 8 ∧ carry (columnSum v V) 5 = 0 ∧
      carry (columnSum v V) (V - 5) = 0 ∧
      columnSum u U 3 = 5 ∧ carry (columnSum u U) 4 = 0 ∧
      carry (columnSum u U) (U - 4) = 0 ∧
      columnSum u U 4 = 4 ∧ carry (columnSum u U) 5 = 0 ∧
      carry (columnSum u U) (U - 5) = 0 ∧
      ∃ r M, Canonical (orbit 196 (tau - 3)) r M ∧
        step (orbit 196 (tau - 3)) = orbit 196 (tau - 2) ∧
        SameIncomingDigits r u M U ∧
        Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum r M) 3) ∧
        ∃ a L, Canonical (orbit 196 (tau - 4)) a L ∧
          step (orbit 196 (tau - 4)) = orbit 196 (tau - 3) ∧
          SameIncomingDigits a r L M ∧
          Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum a L) 3) ∧
          100 ≤ tau - 4 ∧ 5 ≤ L ∧
          carry (columnSum r M) M = 0 ∧ M = U ∧
          carry (columnSum a L) L = 1 ∧ L + 1 = M ∧
          Forced11922Ports M (columnSum r M) ∧
          Growing1018Ports L (columnSum a L)) := Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryActualSeventeenAncestry.Actual12117117Ancestry

example
    (tau H : Nat) (d : Nat → Nat)
    (ht : 105 ≤ tau) (old : Actual12117Ancestry tau H d)
    (h3 : columnSum d H 3 = 1) (h4 : columnSum d H 4 = 17) :
    Actual12117117Ancestry tau H d :=
  Direct196Nongrowth.TwoEntryActualSeventeenAncestry.retain_existing_12117117 tau H d ht old h3 h4

#print axioms Direct196Nongrowth.TwoEntryActualSeventeenAncestry.retain_existing_12117117

example
    (tau H : Nat) (d : Nat → Nat)
    (ht : 105 ≤ tau) (hcan : Canonical (orbit 196 tau) d H)
    (hprefix : wordPrefix (columnSum d H) 3 = [12,1,17])
    (h3 : columnSum d H 3 = 1) (h4 : columnSum d H 4 = 17) :
    Actual12117117Ancestry tau H d :=
  Direct196Nongrowth.TwoEntryActualSeventeenAncestry.actual_12117117_ancestry tau H d ht hcan hprefix h3 h4

#print axioms Direct196Nongrowth.TwoEntryActualSeventeenAncestry.actual_12117117_ancestry

