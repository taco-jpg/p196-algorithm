import P196.Direct196Nongrowth.TenFifthSamePredecessors
import P196.Direct196Nongrowth.Prefix916119FourFiveGrowth

/-! Thin SAME-row composition for current fifth6/7.
TenFifth is genuinely accepted at91f19d45. The new four/five growth
dependency remains uncompiled atd4e65f94; no target acceptance is inferred. -/
namespace P196.Direct196Nongrowth.ActualTenFifthSixSevenThirdGrowth
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem actual196_three_incoming_growths
    (t : Nat) (f a e d : Nat → Nat) (U V W L r : Nat)
    (hf : Canonical (orbit 196 (t-3)) f U)
    (ha : Canonical (orbit 196 (t-2)) a V)
    (he : Canonical (orbit 196 (t-1)) e W)
    (hd : Canonical (orbit 196 t) d L) (hL : 6 ≤ L)
    (hr0 : 6 ≤ r) (hr1 : r ≤ 7)
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4] = [1,7,15,10,r]) :
    P196.Direct196Nongrowth.TenFifthSamePredecessors.FifthHistory a e V W L r ∧
      6 ≤ U ∧ columnSum f U 0 = 18 ∧ carry (columnSum f U) U = 1 ∧
      V = U+1 ∧ L = U+3 := by
  have htwo := P196.Direct196Nongrowth.TenFifthSamePredecessors.actual196_history
    t a e d V W L r ha he hd hL hr0 (by omega) hcurrent
  have hV : 5 ≤ V := by
    have hV6 := htwo.1
    omega
  have hp : wordPrefix (columnSum a V) 5 = [9,16,11,9,r-2] := by
    change [columnSum a V 0,columnSum a V 1,columnSum a V 2,
      columnSum a V 3,columnSum a V 4] = [9,16,11,9,r-2]
    exact htwo.2.2.2.2.2.1
  have hsmall : r-2 = 4 ∨ r-2 = 5 := by omega
  have hsub : (t-2)-1 = t-3 := by omega
  have hf' : Canonical (orbit 196 ((t-2)-1)) f U := by
    simpa only [hsub] using hf
  obtain ⟨hU,houter,hgrow,hVU⟩ :=
    P196.Direct196Nongrowth.Prefix916119FourFiveGrowth.actual196_growth
      (t-2) f a U V (r-2) hsmall hf' ha hV hp
  have hWV := htwo.2.2.1
  have hLW := htwo.2.2.2.1
  exact ⟨htwo,hU,houter,hgrow,hVU,by omega⟩

#print axioms actual196_three_incoming_growths
end P196.Direct196Nongrowth.ActualTenFifthSixSevenThirdGrowth
