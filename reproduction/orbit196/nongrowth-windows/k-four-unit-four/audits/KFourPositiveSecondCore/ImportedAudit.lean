import P196.Direct196Nongrowth.KFourPositiveSecondCore

open Lychrel196 DecimalDigits FoldedDecimal Direct196Nongrowth
open Direct196Nongrowth.KFourPositiveSecondCore
set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (L : Nat)
    (hL : 3≤L) (ha : Admissible L q)
    (hc0 : carry q L=0) (hc1 : carry (row1 q L) L=0)
    (hc2 : carry (row2 q L) L=0) (h0 : q 0=1)
    (hx : 0<q 1) (hx3 : q 1≤3)
    (hfinal : ∀ i, i<L → row3 q L i≤9) : DownstreamPorts q L  := by
  exact @Direct196Nongrowth.KFourPositiveSecondCore.positive_second_downstream q L hL ha hc0 hc1 hc2 h0 hx hx3 hfinal

#print axioms Direct196Nongrowth.KFourPositiveSecondCore.positive_second_downstream

example (q : Nat → Nat) (L : Nat)
    (hL : 3≤L) (ha : Admissible L q)
    (hc0 : carry q L=0) (hc1 : carry (row1 q L) L=0)
    (hc2 : carry (row2 q L) L=0) (h1 : q 1=1)
    (hp : DownstreamPorts q L)
    (hfinal : ∀ i, i<L → row3 q L i≤9) : q 2≤3  := by
  exact @Direct196Nongrowth.KFourPositiveSecondCore.positive_one_next_small q L hL ha hc0 hc1 hc2 h1 hp hfinal

#print axioms Direct196Nongrowth.KFourPositiveSecondCore.positive_one_next_small

example (G : Nat → Nat) (W x : Nat)
    (hW : 3≤W) (ha : Admissible W G) (h0 : G 0=10)
    (hg : carry G W=1)
    (hsix : G 1=0 ∨ G 1=1 ∨ G 1=2 ∨ G 1=9 ∨ G 1=10 ∨ G 1=11)
    (hx : 1≤x) (hx3 : x≤3) (he : nextColumns G W 1=x) :
    IncomingPositive x G W  := by
  exact @Direct196Nongrowth.KFourPositiveSecondCore.positive_second_incoming G W x hW ha h0 hg hsix hx hx3 he

#print axioms Direct196Nongrowth.KFourPositiveSecondCore.positive_second_incoming

example (G : Nat → Nat) (W : Nat)
    (hW : 3≤W) (ha : Admissible W G) (hg : carry G W=1)
    (hp : IncomingPositive 1 G W) (hthird : nextColumns G W 2≤3) :
    (G 1=0 ∧
      ((G 2≤3 ∧ carry G 3=0 ∧ carry G (W-2)=0) ∨
       (10≤G 2 ∧ G 2≤12 ∧ carry G 3=1 ∧ carry G (W-2)=1))) ∨
    (G 1=9 ∧ G 2=9+nextColumns G W 2 ∧ 9≤G 2 ∧ G 2≤12 ∧
      carry G 3=1 ∧ carry G (W-2)=1 ∧
      (G 2=9 → carry G (W-3)=1))  := by
  exact @Direct196Nongrowth.KFourPositiveSecondCore.positive_one_incoming_third G W hW ha hg hp hthird

#print axioms Direct196Nongrowth.KFourPositiveSecondCore.positive_one_incoming_third

example (B G : Nat → Nat) (U W x : Nat)
    (hU : 3≤U) (ha : Admissible U B) (hW : 2≤W)
    (hcols : ∀ i, i<W → nextColumns B U i=G i)
    (hold : PreviousDomain B U) (hx : 1≤x) (hx3 : x≤3)
    (hi : IncomingPositive x G W) : PreviousPositive x B G U  := by
  exact @Direct196Nongrowth.KFourPositiveSecondCore.positive_previous_correlations B G U W x hU ha hW hcols hold hx hx3 hi

#print axioms Direct196Nongrowth.KFourPositiveSecondCore.positive_previous_correlations

example (B G : Nat → Nat) (U : Nat)
    (hU : 3≤U) (ha : Admissible U B) (hg : carry B U=1)
    (h1 : B 1=9) (hl2 : carry B 2=0)
    (hr1 : carry B (U-1)=1) (hr2 : carry B (U-2)=1)
    (hcol : nextColumns B U 2=G 2) (hG : 9≤G 2) :
    B 2=9 ∧ G 2=9 ∧ carry B 3=0 ∧ carry B (U-3)=1  := by
  exact @Direct196Nongrowth.KFourPositiveSecondCore.growing_nine_previous_third B G U hU ha hg h1 hl2 hr1 hr2 hcol hG

#print axioms Direct196Nongrowth.KFourPositiveSecondCore.growing_nine_previous_third

example (B G : Nat → Nat) (U : Nat)
    (hU : 3≤U) (ha : Admissible U B) (hng : carry B U=0)
    (hl2 : carry B 2=0) (hr2 : carry B (U-2)=1)
    (hcol : nextColumns B U 2=G 2) (hGlo : 9≤G 2) (hGhi : G 2≤12) :
    NongrowingThirdCases B G U  := by
  exact @Direct196Nongrowth.KFourPositiveSecondCore.nongrowing_previous_third B G U hU ha hng hl2 hr2 hcol hGlo hGhi

#print axioms Direct196Nongrowth.KFourPositiveSecondCore.nongrowing_previous_third


open Lychrel196 DecimalDigits FoldedDecimal Direct196Nongrowth
open Direct196Nongrowth.KFourPositiveSecondCore
set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (L : Nat) : Nat → Nat  := by
  exact @Direct196Nongrowth.KFourPositiveSecondCore.row1 q L

example (q : Nat → Nat) (L : Nat) : Nat → Nat  := by
  exact @Direct196Nongrowth.KFourPositiveSecondCore.row2 q L

example (q : Nat → Nat) (L : Nat) : Nat → Nat  := by
  exact @Direct196Nongrowth.KFourPositiveSecondCore.row3 q L

example (x a b c y z v l h : Nat) : Prop  := by
  exact @Direct196Nongrowth.KFourPositiveSecondCore.SecondPortCases x a b c y z v l h

example (q : Nat → Nat) (L : Nat) : Prop  := by
  exact @Direct196Nongrowth.KFourPositiveSecondCore.DownstreamPorts q L

example (x : Nat) (G : Nat → Nat) (W : Nat) : Prop  := by
  exact @Direct196Nongrowth.KFourPositiveSecondCore.IncomingPositive x G W

example (B : Nat → Nat) (U : Nat) : Prop  := by
  exact @Direct196Nongrowth.KFourPositiveSecondCore.PreviousDomain B U

example (x : Nat) (B G : Nat → Nat) (U : Nat) : Prop  := by
  exact @Direct196Nongrowth.KFourPositiveSecondCore.PreviousPositive x B G U

example (B G : Nat → Nat) (U : Nat) : Prop  := by
  exact @Direct196Nongrowth.KFourPositiveSecondCore.NongrowingThirdCases B G U

