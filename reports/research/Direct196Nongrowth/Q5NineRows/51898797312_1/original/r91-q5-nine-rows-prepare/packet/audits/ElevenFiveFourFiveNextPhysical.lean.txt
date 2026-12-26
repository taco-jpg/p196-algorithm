import P196.Direct196Nongrowth.ElevenFiveFourFiveNextPhysical

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth
set_option autoImplicit false
set_option Elab.async false

example
    (u : Nat → Nat) (L k : Nat)
    (hu : Admissible L u) (hk0 : 0<k) (hkL : k<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hQg : carry (nextColumns (nextColumns (nextColumns u L) L) L) L=1)
    (hS0 : carry (nextColumns (nextColumns (nextColumns (nextColumns u L) L) L) L) (L+1)=0)
    (hZ0 : carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns u L) L) L) L) (L+1)) (L+1)=0)
    (hUCases : u k=2 ∨ u k=3 ∨ u k=4)
    (hPrevious :
      let T := nextColumns u L
      let R := nextColumns T L
      let Q := nextColumns R L
      Q (k-1)=5 ∧ carry Q (L-(k-1))=0)
    (hCuts :
      let T := nextColumns u L
      let R := nextColumns T L
      let Q := nextColumns R L
      let S := nextColumns Q L
      let Z := nextColumns S (L+1)
      carry u k=0 ∧ carry u (L-k)=0 ∧
      carry T k=1 ∧ carry T (L-k)=0 ∧
      carry R k=0 ∧ carry R (L-k)=1 ∧ carry Q k=0 ∧
      carry S k=1 ∧ carry S (L+1-k)=1 ∧ carry Z k=0)
    (hSmall :
      let T := nextColumns u L
      let R := nextColumns T L
      let Q := nextColumns R L
      let S := nextColumns Q L
      let Z := nextColumns S (L+1)
      let W := nextColumns Z (L+1)
      W k≤9) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    ((u k)=2 ∧ (T k)=4 ∧ (R k)=9 ∧ (Q k)=9 ∧ (carry u (L-(k+1)))=0 ∧ (carry T (L-(k+1)))=0 ∧ (carry R (L-(k+1)))=1) ∨
    ((u k)=2 ∧ (T k)=5 ∧ (R k)=12 ∧ (Q k)=4 ∧ (carry u (L-(k+1)))=1 ∧ (carry T (L-(k+1)))=1 ∧ (carry R (L-(k+1)))=0) ∨
    ((u k)=2 ∧ (T k)=5 ∧ (R k)=12 ∧ (Q k)=5 ∧ (carry u (L-(k+1)))=1 ∧ (carry T (L-(k+1)))=1 ∧ (carry R (L-(k+1)))=1) ∨
    ((u k)=3 ∧ (T k)=6 ∧ (R k)=13 ∧ (Q k)=6 ∧ (carry u (L-(k+1)))=0 ∧ (carry T (L-(k+1)))=0 ∧ (carry R (L-(k+1)))=0) ∨
    ((u k)=3 ∧ (T k)=6 ∧ (R k)=14 ∧ (Q k)=9 ∧ (carry u (L-(k+1)))=0 ∧ (carry T (L-(k+1)))=1 ∧ (carry R (L-(k+1)))=1) ∨
    ((u k)=3 ∧ (T k)=7 ∧ (R k)=16 ∧ (Q k)=13 ∧ (carry u (L-(k+1)))=1 ∧ (carry T (L-(k+1)))=1 ∧ (carry R (L-(k+1)))=1) ∨
    ((u k)=4 ∧ (T k)=8 ∧ (R k)=17 ∧ (Q k)=14 ∧ (carry u (L-(k+1)))=0 ∧ (carry T (L-(k+1)))=0 ∧ (carry R (L-(k+1)))=0) ∨
    ((u k)=4 ∧ (T k)=8 ∧ (R k)=17 ∧ (Q k)=15 ∧ (carry u (L-(k+1)))=0 ∧ (carry T (L-(k+1)))=0 ∧ (carry R (L-(k+1)))=1) ∨
    ((u k)=4 ∧ (T k)=9 ∧ (R k)=9 ∧ (Q k)=9 ∧ (carry u (L-(k+1)))=1 ∧ (carry T (L-(k+1)))=0 ∧ (carry R (L-(k+1)))=1) :=
  ElevenFiveFourFiveNextPhysical.physical_five_tail_nine_rows u L k hu hk0 hkL
    hU0 hT0 hR0 hQg hS0 hZ0 hUCases hPrevious hCuts hSmall

#print axioms ElevenFiveFourFiveNextPhysical.physical_five_tail_nine_rows
