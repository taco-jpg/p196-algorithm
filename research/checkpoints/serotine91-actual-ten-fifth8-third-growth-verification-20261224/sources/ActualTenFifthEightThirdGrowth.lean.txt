import P196.Direct196Nongrowth.TenFifthSamePredecessors
import P196.Direct196Nongrowth.Prefix9161196Growth

/-!
Thin SAME-row composition for the missing current fifth8 case.
TenFifth is accepted at91f19d45; Prefix9161196Growth is a contingent
uncompiled dependency at source5571f1af until its original gate accepts it.
No endpoint here is accepted before both dependencies and this exact
source pass their required original verification.
-/
namespace P196.Direct196Nongrowth.ActualTenFifthEightThirdGrowth
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem actual196_three_incoming_growths
    (t : Nat) (f a e d : Nat → Nat) (U V W L : Nat)
    (hf : Canonical (orbit 196 (t-3)) f U)
    (ha : Canonical (orbit 196 (t-2)) a V)
    (he : Canonical (orbit 196 (t-1)) e W)
    (hd : Canonical (orbit 196 t) d L) (hL : 6 ≤ L)
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4] = [1,7,15,10,8]) :
    P196.Direct196Nongrowth.TenFifthSamePredecessors.FifthHistory a e V W L 8 ∧
      6 ≤ U ∧ columnSum f U 0 = 18 ∧ carry (columnSum f U) U = 1 ∧
      V = U+1 ∧ L = U+3 := by
  have htwo := P196.Direct196Nongrowth.TenFifthSamePredecessors.actual196_history
    t a e d V W L 8 ha he hd hL (by decide) (by decide) hcurrent
  have hV : 5 ≤ V := by
    have hV6 := htwo.1
    omega
  have hp : wordPrefix (columnSum a V) 5 = [9,16,11,9,6] := by
    change [columnSum a V 0,columnSum a V 1,columnSum a V 2,
      columnSum a V 3,columnSum a V 4] = [9,16,11,9,6]
    exact htwo.2.2.2.2.2.1
  have hsub : (t-2)-1 = t-3 := by omega
  have hf' : Canonical (orbit 196 ((t-2)-1)) f U := by
    simpa only [hsub] using hf
  obtain ⟨hU,houter,hgrow,hVU⟩ :=
    P196.Direct196Nongrowth.Prefix9161196Growth.actual196_growth
      (t-2) f a U V hf' ha hV hp
  have hWV := htwo.2.2.1
  have hLW := htwo.2.2.2.1
  exact ⟨htwo,hU,houter,hgrow,hVU,by omega⟩

#print axioms actual196_three_incoming_growths
end P196.Direct196Nongrowth.ActualTenFifthEightThirdGrowth
