import P196.Direct196Nongrowth.ElevenFiveFourMirroredOneLowTerminalRows
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example
    (u : Nat → Nat) (L k : Nat) (hu : Admissible L u) (hk : k<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u k=1) (hUB : carry u (L-k)=1)
    (hTL : carry (nextColumns u L) k=1)
    (hTB : carry (nextColumns u L) (L-k)=0)
    (hRL : carry (nextColumns (nextColumns u L) L) k=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-k)=1) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    (u k=11 ∨ u k=12 ∨ u k=13 ∨ u k=14) ∧
    ((Q k=9 ∨ Q k=10 ∨ Q k=11 ∨ Q k=14) →
      (
  (((u k))=11 ∧ ((T k))=4 ∧ ((R k))=9 ∧ ((Q k))=9 ∧ ((carry u (L-(k+1))))=1 ∧ ((carry T (L-(k+1))))=0 ∧ ((carry R (L-(k+1))))=1 ∧ ((carry u (k+1)))=1 ∧ ((carry T (k+1)))=0 ∧ ((carry R (k+1)))=0) ∨
  (((u k))=12 ∧ ((T k))=6 ∧ ((R k))=14 ∧ ((Q k))=9 ∧ ((carry u (L-(k+1))))=1 ∧ ((carry T (L-(k+1))))=1 ∧ ((carry R (L-(k+1))))=1 ∧ ((carry u (k+1)))=1 ∧ ((carry T (k+1)))=0 ∧ ((carry R (k+1)))=1) ∨
  (((u k))=13 ∧ ((T k))=7 ∧ ((R k))=15 ∧ ((Q k))=10 ∧ ((carry u (L-(k+1))))=0 ∧ ((carry T (L-(k+1))))=0 ∧ ((carry R (L-(k+1))))=0 ∧ ((carry u (k+1)))=1 ∧ ((carry T (k+1)))=0 ∧ ((carry R (k+1)))=1) ∨
  (((u k))=13 ∧ ((T k))=7 ∧ ((R k))=15 ∧ ((Q k))=11 ∧ ((carry u (L-(k+1))))=0 ∧ ((carry T (L-(k+1))))=0 ∧ ((carry R (L-(k+1))))=1 ∧ ((carry u (k+1)))=1 ∧ ((carry T (k+1)))=0 ∧ ((carry R (k+1)))=1) ∨
  (((u k))=13 ∧ ((T k))=8 ∧ ((R k))=17 ∧ ((Q k))=14 ∧ ((carry u (L-(k+1))))=1 ∧ ((carry T (L-(k+1))))=0 ∧ ((carry R (L-(k+1))))=0 ∧ ((carry u (k+1)))=1 ∧ ((carry T (k+1)))=0 ∧ ((carry R (k+1)))=1) ∨
  (((u k))=14 ∧ ((T k))=9 ∧ ((R k))=9 ∧ ((Q k))=9 ∧ ((carry u (L-(k+1))))=0 ∧ ((carry T (L-(k+1))))=0 ∧ ((carry R (L-(k+1))))=1 ∧ ((carry u (k+1)))=1 ∧ ((carry T (k+1)))=1 ∧ ((carry R (k+1)))=0)
)) := by
  simpa only [P196.Direct196Nongrowth.ElevenFiveFourMirroredOneLowTerminalRows.MirroredOneLowRows] using
    P196.Direct196Nongrowth.ElevenFiveFourMirroredOneLowTerminalRows.actual_reflected_mirrored_one_low_rows u L k hu hk hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB

#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredOneLowTerminalRows.actual_reflected_mirrored_one_low_rows
