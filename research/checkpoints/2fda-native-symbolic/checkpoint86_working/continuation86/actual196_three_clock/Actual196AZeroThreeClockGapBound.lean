import P196.Actual196AZeroTagTwoFourteenActual
import P196.Actual196AZeroTenClockGapBound

/-! Combine the two restrictions on the same selected actual history.
Tag zero uses its genuine tenth predecessor; tag two uses the
fourteen-row exclusion. No predecessor is selected a second time. -/

namespace Actual196AZeroThreeClockGapBound

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open OverflowCarryNormalization NormalizationBridge CarryHistory
open SevenColumnProjection Direct196Overflow

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem actual_A0_gap_le_three (t L m : Nat) (d : Nat → Nat)
    (ht : 117≤t) (hm : 1≤m) (hwide : 2*m+9≤L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) (m+5)=ZeroGapA.target m 0) :
    m≤3 := by
  obtain ⟨e,f,g,h,_he,_hf,_hg,_hh,_hce,_hcf,_hcg,_hch,
    _hsource,_hrow,hh0,hrun,hreturn,_hse,_hsf,_hsg,_hsh,
    j,e1,e2,e3,e4,e5,e6,e7,e8,e9,hjoined,htags,_hm6⟩ :=
    Actual196AZeroTagTwoFourteenActual.actual_A0_tagged_gap_three
      t L m d ht hm hwide hcan hp
  rcases htags with hz | htwo
  · subst j
    exact Actual196AZeroTenClockGapBound.joined_tag_zero_gap_le_three
      (t-4) (L-2) m h e1 e2 e3 e4 e5 e6 e7 e8 e9 hjoined
      (by omega) hm (by omega) hh0
      (fun i hi him => (hrun i hi him).1) hreturn
  · exact htwo.2

#print axioms actual_A0_gap_le_three

end Actual196AZeroThreeClockGapBound
