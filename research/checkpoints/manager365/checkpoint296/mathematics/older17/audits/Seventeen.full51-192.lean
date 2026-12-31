import P196.Direct196Nongrowth.TwoEntryActualSeventeenAncestry

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntrySeventeenBackwardCore
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open OverflowCarryNormalization
open Agent124.CodeCert Agent124.Forward Agent124.FwdW3
open SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false

example (L : Nat) (q : Nat → Nat) :
    FoldedDecimal.Admissible L q ↔
    (0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧
  (∀ i, i < L → q i = q (L - 1 - i)) ∧
  (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)) := Iff.rfl

#print axioms FoldedDecimal.Admissible

example (d : Nat → Nat) (L : Nat) (i : Nat) :
    DecimalDigits.reflected d L i =
    (d (L - 1 - i)) := rfl

#print axioms DecimalDigits.reflected

example (d : Nat → Nat) (L : Nat) (i : Nat) :
    DecimalDigits.columnSum d L i =
    (d i + reflected d L i) := rfl

#print axioms DecimalDigits.columnSum

example (q : Nat → Nat) (i : Nat) :
    DecimalDigits.carry q i = (match i with
      | 0 => 0
      | n + 1 => (q n + carry q n) / 10) := by
  cases i <;> rfl

#print axioms DecimalDigits.carry

example (q : Nat → Nat) (i : Nat) :
    DecimalDigits.output q i =
    ((q i + carry q i) % 10) := rfl

#print axioms DecimalDigits.output

example (q : Nat → Nat) (L i : Nat) :
    DecimalDigits.extended q L i =
    (if i < L then output q i else carry q L) := rfl

#print axioms DecimalDigits.extended

example (q : Nat → Nat) (L : Nat) (i : Nat) :
    FoldedDecimal.nextColumns q L i =
    (if carry q L = 0 then columnSum (output q) L i
  else columnSum (extended q L) (L + 1) i) := rfl

#print axioms FoldedDecimal.nextColumns

example (q : Nat → Nat) (L : Nat) :
    FoldedDecimal.nextWidth q L =
    (if carry q L = 0 then L else L + 1) := rfl

#print axioms FoldedDecimal.nextWidth

example (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j))
    (hc : carry q L = 0) :
    nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i)) =
      2 * q i + carry q i + carry q (L - 1 - i) :=
  FoldedDecimal.next_column_no_overflow q L i hi hs hc

#print axioms FoldedDecimal.next_column_no_overflow

example (q : Nat → Nat) (L : Nat)
    (hL : 0 < L) (hc : carry q L = 1) :
    nextColumns q L 0 + 10 * carry q 1 = q 0 + 1 :=
  FoldedDecimal.next_column_overflow_outer q L hL hc

#print axioms FoldedDecimal.next_column_overflow_outer

example (q : Nat → Nat) (L i : Nat)
    (hi0 : 0 < i) (hi : i < L)
    (hs : ∀ j, j < L → q j = q (L - 1 - j))
    (hc : carry q L = 1) :
    nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i + 1)) =
      q i + q (i - 1) + carry q i + carry q (L - i) :=
  FoldedDecimal.next_column_overflow_interior q L i hi0 hi hs hc

#print axioms FoldedDecimal.next_column_overflow_interior

example (q : Nat → Nat) (L : Nat)
    (hq : ∀ i, i < L → q i ≤ 18) :
    ∀ i, i ≤ L → carry q i ≤ 1 :=
  DecimalDigits.carry_bounded q L hq

#print axioms DecimalDigits.carry_bounded

example (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) :
    carry q (i + 1) = (q i + carry q i) / 10 ∧
    carry q (L - i) = (q i + carry q (L - 1 - i)) / 10 :=
  FoldedDecimal.folded_carry_transition q L i hi hs

#print axioms FoldedDecimal.folded_carry_transition

example (n : Nat) (d : Nat → Nat) (L : Nat) :
    DecimalDigits.Canonical n d L ↔
    (0 < L ∧ (∀ i, i < L → d i ≤ 9) ∧ 0 < d (L - 1) ∧ value d L = n) := Iff.rfl

#print axioms DecimalDigits.Canonical

example (n : Nat) (d : Nat → Nat) (L : Nat)
    (hc : Canonical n d L) : Admissible L (columnSum d L) :=
  NormalizationBridge.canonical_admissible n d L hc

#print axioms NormalizationBridge.canonical_admissible

example (K : Nat) :
    ∃ e W, Canonical (Lychrel196.orbit 196 K) e W ∧
      K+11 ≤ 4*W ∧ 2*W ≤ K+7 :=
  DecimalWidthGrowth.numeric196_width_bounds K

#print axioms DecimalWidthGrowth.numeric196_width_bounds

example {n : Nat} {d e : Nat → Nat} {L W : Nat}
    (hd : Canonical n d L) (he : Canonical n e W) :
    L = W ∧ ∀ i, i < L → d i = e i :=
  @SevenColumnKernel.PalindromeBridge.canonical_unique n d e L W hd he

#print axioms SevenColumnKernel.PalindromeBridge.canonical_unique

example (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hcan : Canonical (orbit 196 t) d L) :
    ∃ e K, Canonical (orbit 196 (t - 1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      ∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i :=
  Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hcan

#print axioms Direct196Overflow.ZeroGapASecondActual.previous_columns

example (w z : Nat → Nat) (K R : Nat) :
    SameIncomingDigits w z K R ↔
    (nextWidth (columnSum w K) K = R ∧
      (∀ i, i < R → nextColumns (columnSum w K) K i = columnSum z R i) ∧
      (∀ i, i ≤ K → carry (columnSum w K) i ≤ 1) ∧
      ((carry (columnSum w K) K = 0 ∧ R = K ∧
        ∀ i, i < K → output (columnSum w K) i = z i) ∨
       (carry (columnSum w K) K = 1 ∧ R = K + 1 ∧
        ∀ i, i < K + 1 → extended (columnSum w K) K i = z i))) := by
  constructor
  · intro h
    exact ⟨h.width, h.columns, h.carry_bounds, h.digits⟩
  · rintro ⟨hw, hc, hb, hd⟩
    exact ⟨hw, hc, hb, hd⟩

#print axioms Direct196Nongrowth.KFourUnitFourPreviousImageCore.SameIncomingDigits

example (q : Nat → Nat) (K H : Nat) :
    Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.SixZeroEighteenPorts q K H ↔
    (H = K ∧ carry q 0 = 0 ∧ carry q K = 0 ∧
  q 0 = 6 ∧ carry q 1 = 0 ∧ carry q (K - 1) = 0 ∧
  q 1 = 0 ∧ carry q 2 = 0 ∧ carry q (K - 2) = 1 ∧
  q 2 = 18 ∧ carry q 3 = 1 ∧ carry q (K - 3) = 1) := Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.SixZeroEighteenPorts

example (q : Nat → Nat) (K H : Nat) :
    Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.ThreeZeroNinePorts q K H ↔
    (H = K ∧ carry q 0 = 0 ∧ carry q K = 0 ∧
  q 0 = 3 ∧ carry q 1 = 0 ∧ carry q (K - 1) = 0 ∧
  q 1 = 0 ∧ carry q 2 = 0 ∧ carry q (K - 2) = 0 ∧
  q 2 = 9 ∧ carry q 3 = 0 ∧ carry q (K - 3) = 0) := Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.ThreeZeroNinePorts

example (d : Nat → Nat) (H : Nat) :
    Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.TwelveOneSeventeenDigits d H ↔
    (d 0 = 6 ∧ d 1 = 0 ∧ d 2 = 8 ∧
  d (H - 1) = 6 ∧ d (H - 2) = 1 ∧ d (H - 3) = 9) := Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.TwelveOneSeventeenDigits

example (d : Nat → Nat) (H : Nat) :
    Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.SixZeroEighteenDigits d H ↔
    (d 0 = 3 ∧ d 1 = 0 ∧ d 2 = 9 ∧
  d (H - 1) = 3 ∧ d (H - 2) = 0 ∧ d (H - 3) = 9) := Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.SixZeroEighteenDigits

example (tau H : Nat) (d : Nat → Nat) :
    Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.Actual12117Ancestry tau H d ↔
    (Canonical (orbit 196 tau) d H ∧
  wordPrefix (columnSum d H) 3 = [12,1,17] ∧
  ∃ w K, Canonical (orbit 196 (tau - 1)) w K ∧
    step (orbit 196 (tau - 1)) = orbit 196 tau ∧
    SameIncomingDigits w d K H ∧
    SixZeroEighteenPorts (columnSum w K) K H ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum w K) 3) ∧
    TwelveOneSeventeenDigits d H ∧
    ∃ v J, Canonical (orbit 196 (tau - 2)) v J ∧
      step (orbit 196 (tau - 2)) = orbit 196 (tau - 1) ∧
      SameIncomingDigits v w J K ∧
      ThreeZeroNinePorts (columnSum v J) J K ∧
      Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum v J) 3) ∧
      SixZeroEighteenDigits w K) := Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.Actual12117Ancestry

example
    (tau H : Nat) (d : Nat → Nat)
    (ht : 105 ≤ tau) (hcan : Canonical (orbit 196 tau) d H)
    (hprefix : wordPrefix (columnSum d H) 3 = [12,1,17]) :
    Actual12117Ancestry tau H d :=
  Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.actual_12117_ancestry tau H d ht hcan hprefix

#print axioms Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.actual_12117_ancestry

example
    (n N K R : Nat) (w z : Nat → Nat)
    (hw : Canonical n w K) (hz : Canonical N z R) (hstep : step n = N) :
    SameIncomingDigits w z K R :=
  Direct196Nongrowth.KFourUnitFourPreviousImageCore.canonical_step_digits n N K R w z hw hz hstep

#print axioms Direct196Nongrowth.KFourUnitFourPreviousImageCore.canonical_step_digits

example (n a b : Nat) :
    orbit n (a + b) = orbit (orbit n a) b :=
  LychrelCertificates.orbit_add n a b

#print axioms LychrelCertificates.orbit_add

example (n : Nat) (d q : Nat → Nat) (L k : Nat)
    (hcan : Canonical n d L)
    (hrep : ∀ i, i < L → columnSum d L i = q i) :
    ∃ e, Canonical (orbit n k) e (iterPairs q L k).1 ∧
      (∀ i, i < (iterPairs q L k).1 →
        columnSum e (iterPairs q L k).1 i = (iterPairs q L k).2 i) :=
  OverflowCarryNormalization.iterPairs_representation n d q L k hcan hrep

#print axioms OverflowCarryNormalization.iterPairs_representation

example (q : Nat → Nat) (L s : Nat) :
    L ≤ (OverflowCarryNormalization.iterPairs q L s).1 :=
  Agent124.Forward.iterPairs_width_ge q L s

#print axioms Agent124.Forward.iterPairs_width_ge

example {t : CodeTree} {k : Nat} (hk0 : 0 < k) (hk : k ≤ 32)
    (closed : t.All (fun c _ => fwdOK t k c = true))
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hkL : k ≤ L)
    (h0 : Mem t (wordPrefix q k)) (s : Nat) :
    Mem t (wordPrefix (iterPairs q L s).2 k) :=
  @Agent124.Forward.invariant t k hk0 hk closed q L ha hkL h0 s

#print axioms Agent124.Forward.invariant

example (t : CodeTree) (w : List Nat) :
    Agent124.Forward.Mem t w ↔ (lookupC t (wordCode w)).isSome = true := Iff.rfl

#print axioms Agent124.Forward.Mem

example : Agent124.Forward.N100 = 44757771534490515617290699271561508443627774644 := rfl

#print axioms Agent124.Forward.N100

example (i : Nat) :
    Agent124.Forward.d100 i = (Agent124.Forward.N100 / 10 ^ i) % 10 := rfl

#print axioms Agent124.Forward.d100

example : Agent124.Forward.q100 = columnSum Agent124.Forward.d100 47 := rfl

#print axioms Agent124.Forward.q100

example : Canonical N100 d100 47 :=
  Agent124.Forward.canonical100 

#print axioms Agent124.Forward.canonical100

example : orbit 196 100 = N100 :=
  Agent124.Forward.orbit196_100 

#print axioms Agent124.Forward.orbit196_100

example : Agent124.FwdW3.fset = (.node 10527 0 (.node 9080 0 (.node 8365 0 (.node 7754 0 leaf0000 leaf0001) (.node 8656 0 leaf0002 leaf0003)) (.node 9948 0 (.node 9488 0 leaf0004 leaf0005) (.node 10230 0 leaf0006 leaf0007))) (.node 12190 0 (.node 11399 0 (.node 10854 0 leaf0008 leaf0009) (.node 11739 0 leaf0010 leaf0011)) (.node 13121 0 (.node 12843 0 leaf0012 leaf0013) (.node 13416 0 leaf0014 leaf0015)))) := rfl

#print axioms Agent124.FwdW3.fset

example : fset.All (fun c _ => fwdOK fset 3 c = true) :=
  Agent124.FwdW3.closed 

#print axioms Agent124.FwdW3.closed

example : Mem fset (wordPrefix q100 3) :=
  Agent124.FwdW3.init 

#print axioms Agent124.FwdW3.init

example (q : Nat → Nat) (k : Nat) :
    SevenColumnProjection.wordPrefix q k = SevenColumnProjection.segment q 0 k := rfl

#print axioms SevenColumnProjection.wordPrefix

example (q : Nat → Nat) (start n : Nat) :
    SevenColumnProjection.segment q start n =
      (match n with
       | 0 => []
       | j + 1 => q start :: SevenColumnProjection.segment q (start + 1) j) := by
  cases n <;> rfl

#print axioms SevenColumnProjection.segment

example (q : Nat → Nat) (L s : Nat) :
    OverflowCarryNormalization.iterPairs q L s =
      (match s with
       | 0 => (L,q)
       | j + 1 =>
         let prev := OverflowCarryNormalization.iterPairs q L j
         (nextWidth prev.2 prev.1, nextColumns prev.2 prev.1)) := by
  cases s <;> rfl

#print axioms OverflowCarryNormalization.iterPairs

example (n k : Nat) :
    Lychrel196.orbit n k =
      (match k with
       | 0 => n
       | j + 1 => Lychrel196.step (Lychrel196.orbit n j)) := by
  cases k <;> rfl

#print axioms Lychrel196.orbit

example (n : Nat) : Lychrel196.step n = n + Lychrel196.reverse10 n := rfl

#print axioms Lychrel196.step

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

