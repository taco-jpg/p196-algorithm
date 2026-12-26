import P196.Direct196Nongrowth.ElevenFiveFourMirroredFourSmallFollowing
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example
    (u : Nat → Nat) (L k : Nat) (hu : Admissible L u) (hkL : k<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hUL : carry u k=0) (hUB : carry u (L-k)=0)
    (hTL : carry (nextColumns u L) k=1)
    (hTB : carry (nextColumns u L) (L-k)=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-k)=1) :
    u k=2 ∨ u k=3 ∨ u k=4 := by
  exact P196.Direct196Nongrowth.ElevenFiveFourMirroredFourSmallFollowing.physical_low_zero_one_back_zero_zero_one u L k hu hkL hU0 hT0 hUL hUB hTL hTB hRB

example
    (u : Nat → Nat) (L k : Nat) (hu : Admissible L u) (hkL : k<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u k=0) (hUB : carry u (L-k)=0)
    (hTL : carry (nextColumns u L) k=1)
    (hTB : carry (nextColumns u L) (L-k)=0)
    (hRL : carry (nextColumns (nextColumns u L) L) k=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-k)=1)
    (hCover : nextColumns (nextColumns (nextColumns u L) L) L k=9 ∨
      nextColumns (nextColumns (nextColumns u L) L) L k=10 ∨
      nextColumns (nextColumns (nextColumns u L) L) L k=11 ∨
      nextColumns (nextColumns (nextColumns u L) L) L k=14) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    carry u (L-(k+1))≤1 ∧ carry T (L-(k+1))≤1 ∧ carry R (L-(k+1))≤1 ∧
    (    (u k=2 ∧ T k=4 ∧ R k=9 ∧ Q k=9 ∧ carry u (L-(k+1))=0 ∧ carry T (L-(k+1))=0 ∧ carry R (L-(k+1))=1 ∧ carry u (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=0) ∨
    (u k=3 ∧ T k=6 ∧ R k=14 ∧ Q k=9 ∧ carry u (L-(k+1))=0 ∧ carry T (L-(k+1))=1 ∧ carry R (L-(k+1))=1 ∧ carry u (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=1) ∨
    (u k=3 ∧ T k=7 ∧ R k=15 ∧ Q k=10 ∧ carry u (L-(k+1))=1 ∧ carry T (L-(k+1))=0 ∧ carry R (L-(k+1))=0 ∧ carry u (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=1) ∨
    (u k=3 ∧ T k=7 ∧ R k=15 ∧ Q k=11 ∧ carry u (L-(k+1))=1 ∧ carry T (L-(k+1))=0 ∧ carry R (L-(k+1))=1 ∧ carry u (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=1) ∨
    (u k=4 ∧ T k=8 ∧ R k=17 ∧ Q k=14 ∧ carry u (L-(k+1))=0 ∧ carry T (L-(k+1))=0 ∧ carry R (L-(k+1))=0 ∧ carry u (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=1) ∨
    (u k=4 ∧ T k=9 ∧ R k=9 ∧ Q k=9 ∧ carry u (L-(k+1))=1 ∧ carry T (L-(k+1))=0 ∧ carry R (L-(k+1))=1 ∧ carry u (k+1)=0 ∧ carry T (k+1)=1 ∧ carry R (k+1)=0)) := by
  exact P196.Direct196Nongrowth.ElevenFiveFourMirroredFourSmallFollowing.physical_mirrored_low_zero_one_rows u L k hu hkL hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hCover

example
    (e u : Nat → Nat) (E L k : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hLE : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hk0 : 0<k) (hRoom : k+1<E)
    (hEPrevious : e (k-1)=3+9*carry e (E-(k-1)))
    (hELow : carry e k=carry e (E-(k-1)))
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u k=0) (hUB : carry u (L-k)=0)
    (hTL : carry (nextColumns u L) k=1)
    (hTB : carry (nextColumns u L) (L-k)=0)
    (hRL : carry (nextColumns (nextColumns u L) L) k=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-k)=1)
    (hCover : nextColumns (nextColumns (nextColumns u L) L) L k=9 ∨
      nextColumns (nextColumns (nextColumns u L) L) L k=10 ∨
      nextColumns (nextColumns (nextColumns u L) L) L k=11 ∨
      nextColumns (nextColumns (nextColumns u L) L) L k=14) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    (    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    carry u (L-(k+1))≤1 ∧ carry T (L-(k+1))≤1 ∧ carry R (L-(k+1))≤1 ∧
    (    (u k=2 ∧ T k=4 ∧ R k=9 ∧ Q k=9 ∧ carry u (L-(k+1))=0 ∧ carry T (L-(k+1))=0 ∧ carry R (L-(k+1))=1 ∧ carry u (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=0) ∨
    (u k=3 ∧ T k=6 ∧ R k=14 ∧ Q k=9 ∧ carry u (L-(k+1))=0 ∧ carry T (L-(k+1))=1 ∧ carry R (L-(k+1))=1 ∧ carry u (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=1) ∨
    (u k=3 ∧ T k=7 ∧ R k=15 ∧ Q k=10 ∧ carry u (L-(k+1))=1 ∧ carry T (L-(k+1))=0 ∧ carry R (L-(k+1))=0 ∧ carry u (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=1) ∨
    (u k=3 ∧ T k=7 ∧ R k=15 ∧ Q k=11 ∧ carry u (L-(k+1))=1 ∧ carry T (L-(k+1))=0 ∧ carry R (L-(k+1))=1 ∧ carry u (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=1) ∨
    (u k=4 ∧ T k=8 ∧ R k=17 ∧ Q k=14 ∧ carry u (L-(k+1))=0 ∧ carry T (L-(k+1))=0 ∧ carry R (L-(k+1))=0 ∧ carry u (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=1) ∨
    (u k=4 ∧ T k=9 ∧ R k=9 ∧ Q k=9 ∧ carry u (L-(k+1))=1 ∧ carry T (L-(k+1))=0 ∧ carry R (L-(k+1))=1 ∧ carry u (k+1)=0 ∧ carry T (k+1)=1 ∧ carry R (k+1)=0))) ∧
    carry e (E-(k-1))≤1 ∧ carry e (E-k)≤1 ∧
    carry e (E-(k+1))≤1 ∧ carry e (k+1)≤1 ∧
    e k+carry e (E-k)+3=u k+10*carry e (k+1) ∧
    u k≠2 ∧
    (    (u k=3 ∧ T k=6 ∧ R k=14 ∧ Q k=9 ∧ carry u (L-(k+1))=0 ∧ carry T (L-(k+1))=1 ∧ carry R (L-(k+1))=1 ∧ carry u (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=1) ∨
    (u k=3 ∧ T k=7 ∧ R k=15 ∧ Q k=10 ∧ carry u (L-(k+1))=1 ∧ carry T (L-(k+1))=0 ∧ carry R (L-(k+1))=0 ∧ carry u (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=1) ∨
    (u k=3 ∧ T k=7 ∧ R k=15 ∧ Q k=11 ∧ carry u (L-(k+1))=1 ∧ carry T (L-(k+1))=0 ∧ carry R (L-(k+1))=1 ∧ carry u (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=1) ∨
    (u k=4 ∧ T k=8 ∧ R k=17 ∧ Q k=14 ∧ carry u (L-(k+1))=0 ∧ carry T (L-(k+1))=0 ∧ carry R (L-(k+1))=0 ∧ carry u (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=1) ∨
    (u k=4 ∧ T k=9 ∧ R k=9 ∧ Q k=9 ∧ carry u (L-(k+1))=1 ∧ carry T (L-(k+1))=0 ∧ carry R (L-(k+1))=1 ∧ carry u (k+1)=0 ∧ carry T (k+1)=1 ∧ carry R (k+1)=0)) ∧
    (    (u k=3 ∧ ((e k=0 ∧ carry e (E-k)=0 ∧ carry e (k+1)=0) ∨
      (e k=9 ∧ carry e (E-k)=1 ∧ carry e (E-(k+1))=1 ∧
        carry e (k+1)=1 ∧ carry e (E-(k-1))=1))) ∨
    (u k=4 ∧ ((e k=1 ∧ carry e (E-k)=0 ∧ carry e (k+1)=0) ∨
      (e k=10 ∧ carry e (E-k)=1 ∧ carry e (k+1)=1)))) := by
  exact P196.Direct196Nongrowth.ElevenFiveFourMirroredFourSmallFollowing.physical_mirrored_four_incoming_rows e u E L k he hu hLE heg heu hk0 hRoom hEPrevious hELow hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hCover

#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredFourSmallFollowing.physical_low_zero_one_back_zero_zero_one
#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredFourSmallFollowing.physical_mirrored_low_zero_one_rows
#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredFourSmallFollowing.physical_mirrored_four_incoming_rows
