import P196.Actual196NongrowthAdjacency.TwoNongrowthHead
import P196.Actual196NongrowthAdjacency.OneNineResidual
import P196.Actual196NongrowthAdjacency.OneNineNextColumn
import P196.Actual196NongrowthAdjacency.OneNineTwoNongrowth

/-! UNCOMPILED explicit full-type audit of the frozen four-module/16-endpoint packet. -/

set_option Elab.async false
set_option autoImplicit false

namespace P196.Actual196NongrowthAdjacency.TwoNongrowthHead

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open P196.Agent9.InverseFibers
open DecimalPrefixObstruction

example {a r0 r1 t0 t1 : Symbol} {p1 p2 v1 v2 : State}
    (ha : a.val = 8 ∨ a.val = 17)
    (hr0 : Local 10 0 p1 r0.val) (hr1 : Local a p1 p2 r1.val)
    (ht0 : Local r0 0 v1 t0.val) (ht1 : Local r1 v1 v2 t1.val) :
    t0.val = 2 ∧ (t1.val = 12 ∨ t1.val = 14) := by
  exact @P196.Actual196NongrowthAdjacency.TwoNongrowthHead.double_head a r0 r1 t0 t1 p1 p2 v1 v2 ha hr0 hr1 ht0 ht1

#print axioms P196.Actual196NongrowthAdjacency.TwoNongrowthHead.double_head

example (t : Nat → Nat) (L : Nat)
    (ht : Admissible L t) (hL : 2 ≤ L)
    (hc0 : carry t L = 0) (hc1 : carry (nextColumns t L) L = 0)
    (hq0 : nextColumns (nextColumns t L) L 0 = 10)
    (hq1 : nextColumns (nextColumns t L) L 1 = 8 ∨
      nextColumns (nextColumns t L) L 1 = 17) :
    Head t := by
  exact @P196.Actual196NongrowthAdjacency.TwoNongrowthHead.two_nongrowth_head t L ht hL hc0 hc1 hq0 hq1

#print axioms P196.Actual196NongrowthAdjacency.TwoNongrowthHead.two_nongrowth_head

example (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L) (hL : 2 ≤ L)
    (hc0 : carry (columnSum d L) L = 0)
    (hc1 : carry (nextColumns (columnSum d L) L) L = 0)
    (hq0 : nextColumns (nextColumns (columnSum d L) L) L 0 = 10)
    (hq1 : nextColumns (nextColumns (columnSum d L) L) L 1 = 8 ∨
      nextColumns (nextColumns (columnSum d L) L) L 1 = 17) :
    Head (columnSum d L) := by
  exact @P196.Actual196NongrowthAdjacency.TwoNongrowthHead.canonical_two_nongrowth_head n d L hcan hL hc0 hc1 hq0 hq1

#print axioms P196.Actual196NongrowthAdjacency.TwoNongrowthHead.canonical_two_nongrowth_head

example (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hN : 3 ≤ nextWidth q L)
    (hp : Head (nextColumns q L)) :
    carry q L = 0 := by
  exact @P196.Actual196NongrowthAdjacency.TwoNongrowthHead.head_predecessor_zero q L ha hN hp

#print axioms P196.Actual196NongrowthAdjacency.TwoNongrowthHead.head_predecessor_zero

example (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hN : 3 ≤ nextWidth q L)
    (hc0 : carry (nextColumns q L) (nextWidth q L) = 0)
    (hc1 : carry (nextColumns (nextColumns q L) (nextWidth q L))
      (nextWidth q L) = 0)
    (hq0 : nextColumns (nextColumns (nextColumns q L) (nextWidth q L))
      (nextWidth q L) 0 = 10)
    (hq1 : nextColumns (nextColumns (nextColumns q L) (nextWidth q L))
        (nextWidth q L) 1 = 8 ∨
      nextColumns (nextColumns (nextColumns q L) (nextWidth q L))
        (nextWidth q L) 1 = 17) :
    carry q L = 0 := by
  exact @P196.Actual196NongrowthAdjacency.TwoNongrowthHead.two_nongrowth_preceding_zero q L ha hN hc0 hc1 hq0 hq1

#print axioms P196.Actual196NongrowthAdjacency.TwoNongrowthHead.two_nongrowth_preceding_zero

example (n : Nat) (d e : Nat → Nat) (W L : Nat)
    (hsource : Canonical n d W) (htarget : Canonical (step n) e L)
    (hL : 3 ≤ L) (hp : Head (columnSum e L)) :
    carry (columnSum d W) W = 0 ∧ W = L := by
  exact @P196.Actual196NongrowthAdjacency.TwoNongrowthHead.canonical_head_predecessor_zero n d e W L hsource htarget hL hp

#print axioms P196.Actual196NongrowthAdjacency.TwoNongrowthHead.canonical_head_predecessor_zero

example (t : Nat) (e d : Nat → Nat) (W L : Nat)
    (hprev : Canonical (orbit 196 t) e W)
    (hcan : Canonical (orbit 196 (t+1)) d L) (hL : 3 ≤ L)
    (hc0 : carry (columnSum d L) L = 0)
    (hc1 : carry (nextColumns (columnSum d L) L) L = 0)
    (hq0 : nextColumns (nextColumns (columnSum d L) L) L 0 = 10)
    (hq1 : nextColumns (nextColumns (columnSum d L) L) L 1 = 8 ∨
      nextColumns (nextColumns (columnSum d L) L) L 1 = 17) :
    carry (columnSum e W) W = 0 ∧ W = L := by
  exact @P196.Actual196NongrowthAdjacency.TwoNongrowthHead.actual196_two_nongrowth_preceding_zero t e d W L hprev hcan hL hc0 hc1 hq0 hq1

#print axioms P196.Actual196NongrowthAdjacency.TwoNongrowthHead.actual196_two_nongrowth_preceding_zero

end P196.Actual196NongrowthAdjacency.TwoNongrowthHead

namespace P196.Actual196NongrowthAdjacency.OneNineResidual

open DecimalDigits FoldedDecimal Lychrel196
open P196.Agent9.InverseFibers
open NongrowthPrefix (thirdColumns)

example {a b r0 r1 r2 t0 t1 t2 u0 u1 u2 : Symbol}
    {p1 p2 p3 v1 v2 v3 w1 w2 w3 : State}
    (ha : a.val = 8 ∨ a.val = 17)
    (hprev : u0.val = 1 → u1.val ≤ u2.val + 2)
    (hr0 : Local 10 0 p1 r0.val)
    (hr1 : Local a p1 p2 r1.val) (hr2 : Local b p2 p3 r2.val)
    (ht0 : Local r0 0 v1 t0.val)
    (ht1 : Local r1 v1 v2 t1.val) (ht2 : Local r2 v2 v3 t2.val)
    (hu0 : Local t0 0 w1 u0.val)
    (hu1 : Local t1 w1 w2 u1.val) (hu2 : Local t2 w2 w3 u2.val) :
    u0.val = 1 ∧ a.val = 8 ∧ b.val = 18 ∧ u1.val = 6 ∧ u2.val = 4 := by
  exact @P196.Actual196NongrowthAdjacency.OneNineResidual.triple_prefix_residual a b r0 r1 r2 t0 t1 t2 u0 u1 u2 p1 p2 p3 v1 v2 v3 w1 w2 w3 ha hprev hr0 hr1 hr2 ht0 ht1 ht2 hu0 hu1 hu2

#print axioms P196.Actual196NongrowthAdjacency.OneNineResidual.triple_prefix_residual

example (u : Nat → Nat) (L : Nat)
    (hu : Admissible L u) (hL : 3 ≤ L)
    (hc0 : carry u L = 0)
    (hc1 : carry (nextColumns u L) L = 0)
    (hc2 : carry (nextColumns (nextColumns u L) L) L = 0)
    (hq0 : thirdColumns u L 0 = 10)
    (hq1 : thirdColumns u L 1 = 8 ∨ thirdColumns u L 1 = 17)
    (hprev : u 0 = 1 → u 1 ≤ u 2 + 2) :
    u 0 = 1 ∧ thirdColumns u L 1 = 8 ∧ thirdColumns u L 2 = 18 ∧
      u 1 = 6 ∧ u 2 = 4 := by
  exact @P196.Actual196NongrowthAdjacency.OneNineResidual.three_nongrowth_prefix_residual u L hu hL hc0 hc1 hc2 hq0 hq1 hprev

#print axioms P196.Actual196NongrowthAdjacency.OneNineResidual.three_nongrowth_prefix_residual

example (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L) (hL : 3 ≤ L)
    (hc0 : carry (columnSum d L) L = 0)
    (hc1 : carry (nextColumns (columnSum d L) L) L = 0)
    (hc2 : carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0)
    (hq0 : thirdColumns (columnSum d L) L 0 = 10)
    (hq1 : thirdColumns (columnSum d L) L 1 = 8 ∨
      thirdColumns (columnSum d L) L 1 = 17)
    (hprev : columnSum d L 0 = 1 → columnSum d L 1 ≤ columnSum d L 2 + 2) :
    columnSum d L 0 = 1 ∧ thirdColumns (columnSum d L) L 1 = 8 ∧
      thirdColumns (columnSum d L) L 2 = 18 ∧
      columnSum d L 1 = 6 ∧ columnSum d L 2 = 4 := by
  exact @P196.Actual196NongrowthAdjacency.OneNineResidual.canonical_three_nongrowth_prefix_residual n d L hcan hL hc0 hc1 hc2 hq0 hq1 hprev

#print axioms P196.Actual196NongrowthAdjacency.OneNineResidual.canonical_three_nongrowth_prefix_residual

end P196.Actual196NongrowthAdjacency.OneNineResidual

namespace P196.Actual196NongrowthAdjacency.OneNineNextColumn

open DecimalDigits FoldedDecimal Lychrel196
open P196.Agent9.InverseFibers
open NongrowthPrefix (thirdColumns)

example {b r t u : Symbol} {p v w : State}
    (hb : b.val = 0 ∨ b.val = 9)
    (hr : Local b 0 p r.val) (ht : Local r 2 v t.val)
    (hu : Local t 1 w u.val) :
    b.val = 9 ∧ r.val = 4 ∧ t.val = 1 ∧ u.val = 10 ∧ v = 1 ∧ w = 3 := by
  exact @P196.Actual196NongrowthAdjacency.OneNineNextColumn.residual_fourth_column b r t u p v w hb hr ht hu

#print axioms P196.Actual196NongrowthAdjacency.OneNineNextColumn.residual_fourth_column

example {r t u : Symbol} {v w : State}
    (ht : Local r 1 v t.val) (hu : Local t 3 w u.val)
    (hb : u.val ≤ 10) :
    False := by
  exact @P196.Actual196NongrowthAdjacency.OneNineNextColumn.residual_fifth_column_impossible r t u v w ht hu hb

#print axioms P196.Actual196NongrowthAdjacency.OneNineNextColumn.residual_fifth_column_impossible

example (u : Nat → Nat) (L : Nat)
    (hu : Admissible L u) (hL : 3 ≤ L)
    (hc0 : carry u L = 0)
    (hc1 : carry (nextColumns u L) L = 0)
    (hc2 : carry (nextColumns (nextColumns u L) L) L = 0)
    (hq0 : thirdColumns u L 0 = 10)
    (hq1 : thirdColumns u L 1 = 8 ∨ thirdColumns u L 1 = 17)
    (hq3 : thirdColumns u L 3 = 0 ∨ thirdColumns u L 3 = 9)
    (hprev : u 0 = 1 → u 1 ≤ u 2 + 2)
    (hnext : 5 ≤ L → u 0 = 1 → u 1 = 6 → u 2 = 4 → u 3 = 10 → u 4 ≤ 10) :
    False := by
  exact @P196.Actual196NongrowthAdjacency.OneNineNextColumn.three_nongrowth_residual_next_impossible u L hu hL hc0 hc1 hc2 hq0 hq1 hq3 hprev hnext

#print axioms P196.Actual196NongrowthAdjacency.OneNineNextColumn.three_nongrowth_residual_next_impossible

example (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L) (hL : 3 ≤ L)
    (hc0 : carry (columnSum d L) L = 0)
    (hc1 : carry (nextColumns (columnSum d L) L) L = 0)
    (hc2 : carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0)
    (hq0 : thirdColumns (columnSum d L) L 0 = 10)
    (hq1 : thirdColumns (columnSum d L) L 1 = 8 ∨
      thirdColumns (columnSum d L) L 1 = 17)
    (hq3 : thirdColumns (columnSum d L) L 3 = 0 ∨
      thirdColumns (columnSum d L) L 3 = 9)
    (hprev : columnSum d L 0 = 1 → columnSum d L 1 ≤ columnSum d L 2 + 2)
    (hnext : 5 ≤ L → columnSum d L 0 = 1 → columnSum d L 1 = 6 →
      columnSum d L 2 = 4 → columnSum d L 3 = 10 → columnSum d L 4 ≤ 10) :
    False := by
  exact @P196.Actual196NongrowthAdjacency.OneNineNextColumn.canonical_three_nongrowth_residual_next_impossible n d L hcan hL hc0 hc1 hc2 hq0 hq1 hq3 hprev hnext

#print axioms P196.Actual196NongrowthAdjacency.OneNineNextColumn.canonical_three_nongrowth_residual_next_impossible

end P196.Actual196NongrowthAdjacency.OneNineNextColumn

namespace P196.Actual196NongrowthAdjacency.OneNineTwoNongrowth

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open NongrowthPrefix (thirdColumns)
open IncomingNineParity

example (n t : Nat) (hn : 0 < n) (ht : 2 ≤ t) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit n t) d L) (hL : 3 ≤ L)
    (hz0 : carry (columnSum d L) L = 0)
    (hz1 : carry (nextColumns (columnSum d L) L) L = 0)
    (hg : carry (twoColumns (columnSum d L) L) L = 1)
    (h0 : carry (nextColumns (twoColumns (columnSum d L) L) L) (L+1) = 0)
    (h1 : carry (nextColumns (nextColumns (twoColumns (columnSum d L) L) L)
      (L+1)) (L+1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns
      (twoColumns (columnSum d L) L) L) (L+1)) (L+1)) (L+1) = 0)
    (h9 : nextColumns (twoColumns (columnSum d L) L) L 1 = 9) :
    ¬ Palindrome (orbit n (t+6)) := by
  exact @P196.Actual196NongrowthAdjacency.OneNineTwoNongrowth.ordinary_001000_one_nine_impossible n t hn ht d L hcan hL hz0 hz1 hg h0 h1 h2 h9

#print axioms P196.Actual196NongrowthAdjacency.OneNineTwoNongrowth.ordinary_001000_one_nine_impossible

example (t : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L) (hL : 3 ≤ L)
    (hz0 : carry (columnSum d L) L = 0)
    (hz1 : carry (nextColumns (columnSum d L) L) L = 0)
    (hg : carry (twoColumns (columnSum d L) L) L = 1)
    (h0 : carry (nextColumns (twoColumns (columnSum d L) L) L) (L+1) = 0)
    (h1 : carry (nextColumns (nextColumns (twoColumns (columnSum d L) L) L)
      (L+1)) (L+1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns
      (twoColumns (columnSum d L) L) L) (L+1)) (L+1)) (L+1) = 0)
    (h9 : nextColumns (twoColumns (columnSum d L) L) L 1 = 9) :
    ¬ Palindrome (orbit 196 (t+6)) := by
  exact @P196.Actual196NongrowthAdjacency.OneNineTwoNongrowth.actual196_001000_one_nine_excludes_palindrome t d L hcan hL hz0 hz1 hg h0 h1 h2 h9

#print axioms P196.Actual196NongrowthAdjacency.OneNineTwoNongrowth.actual196_001000_one_nine_excludes_palindrome

end P196.Actual196NongrowthAdjacency.OneNineTwoNongrowth

