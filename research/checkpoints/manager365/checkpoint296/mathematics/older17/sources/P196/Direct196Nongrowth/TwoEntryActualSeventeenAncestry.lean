import P196.Direct196Nongrowth.TwoEntrySeventeenBackwardCore
import P196.Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry

/-! SOURCE_ONLY_UNCOMPILED. The existing actual12117 witnesses are retained.
The survivor q3=1,q4=17 forces two more genuine incoming rows and all listed
correlated ports. Both older FwdW3 prefixes remain possible in the original
table. This is a necessary ancestry restriction, not an orbit occurrence or
an exclusion. No complete-family module or new caller width is used. -/
namespace Direct196Nongrowth.TwoEntryActualSeventeenAncestry

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntrySeventeenBackwardCore
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
set_option autoImplicit false
set_option Elab.async false

def Actual12117117Ancestry (tau H : Nat) (d : Nat → Nat) : Prop :=
  Actual12117Ancestry tau H d ∧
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
          Growing1018Ports L (columnSum a L)

private theorem actual_prefix_mem (t H : Nat) (d : Nat → Nat)
    (ht : 100 ≤ t) (hcan : Canonical (orbit 196 t) d H) :
    Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum d H) 3) := by
  have htime : 100 + (t - 100) = t := by omega
  have horbit := LychrelCertificates.orbit_add 196 100 (t - 100)
  rw [htime, Agent124.Forward.orbit196_100] at horbit
  obtain ⟨e, he, hrep⟩ := OverflowCarryNormalization.iterPairs_representation
    Agent124.Forward.N100 Agent124.Forward.d100 Agent124.Forward.q100
    47 (t - 100) Agent124.Forward.canonical100 (fun _ _ => rfl)
  have hd' : Canonical (orbit Agent124.Forward.N100 (t - 100)) d H := by
    rw [← horbit]
    exact hcan
  obtain ⟨hwidth, hdigits⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique he hd'
  have h47 := Agent124.Forward.iterPairs_width_ge
    Agent124.Forward.q100 47 (t - 100)
  have hH3 : 3 ≤ H := by omega
  have hcols (i : Nat) (hi : i < H) :
      columnSum d H i =
        (OverflowCarryNormalization.iterPairs Agent124.Forward.q100 47 (t - 100)).2 i := by
    have hi' : i <
        (OverflowCarryNormalization.iterPairs Agent124.Forward.q100 47 (t - 100)).1 := by
      rw [hwidth]
      exact hi
    have hj' :
        (OverflowCarryNormalization.iterPairs Agent124.Forward.q100 47 (t - 100)).1 - 1 - i <
        (OverflowCarryNormalization.iterPairs Agent124.Forward.q100 47 (t - 100)).1 := by
      omega
    have h := hrep i hi'
    unfold columnSum reflected at h
    rw [hdigits i hi', hdigits _ hj', hwidth] at h
    exact h
  have ha : Admissible 47 Agent124.Forward.q100 :=
    NormalizationBridge.canonical_admissible
      Agent124.Forward.N100 Agent124.Forward.d100 47 Agent124.Forward.canonical100
  have hm := Agent124.Forward.invariant
    (by decide : 0 < 3) (by decide : 3 ≤ 32) Agent124.FwdW3.closed
    Agent124.Forward.q100 47 ha (by decide) Agent124.FwdW3.init (t - 100)
  change Agent124.Forward.Mem Agent124.FwdW3.fset
    [(OverflowCarryNormalization.iterPairs Agent124.Forward.q100 47 (t - 100)).2 0,
     (OverflowCarryNormalization.iterPairs Agent124.Forward.q100 47 (t - 100)).2 1,
     (OverflowCarryNormalization.iterPairs Agent124.Forward.q100 47 (t - 100)).2 2] at hm
  rw [← hcols 0 (by omega), ← hcols 1 (by omega), ← hcols 2 (by omega)] at hm
  exact hm

theorem retain_existing_12117117
    (tau H : Nat) (d : Nat → Nat)
    (ht : 105 ≤ tau) (old : Actual12117Ancestry tau H d)
    (h3 : columnSum d H 3 = 1) (h4 : columnSum d H 4 = 17) :
    Actual12117117Ancestry tau H d := by
  have original := old
  rcases old with
    ⟨_hcan, _hprefix, v, V, hv, stepV, hVQ, vports, vmem, qdigits,
      u, U, hu, stepU, hUV, uports, umem, vdigits⟩
  have retainedV := vports
  have retainedU := uports
  rcases vports with
    ⟨hHV, _vz, vend, _v0, _vl1, _vb1, _v1, _vl2, _vb2, _v2, vl3, vb3⟩
  rcases uports with
    ⟨hVU, _uz, uend, u0, _ul1, _ub1, u1, _ul2, _ub2, u2, ul3, ub3⟩
  subst H
  subst V
  have huA : Admissible U (columnSum u U) :=
    NormalizationBridge.canonical_admissible _ _ _ hu
  have hvA : Admissible U (columnSum v U) :=
    NormalizationBridge.canonical_admissible _ _ _ hv
  have hU : 6 ≤ U := by
    obtain ⟨e, K, he, lower, _upper⟩ :=
      DecimalWidthGrowth.numeric196_width_bounds (tau - 2)
    have sameWidth : K = U :=
      (SevenColumnKernel.PalindromeBridge.canonical_unique he hu).1
    omega
  obtain ⟨v3, vl4, vb4, v4, vl5, vb5, u3, ul4, ub4, u4, ul5, ub5⟩ :=
    retained_ng_maps_force_30954_tail U
      (columnSum u U) (columnSum v U) (columnSum d U)
      huA hvA uend vend hUV.columns hVQ.columns (by omega)
      ul3 ub3 vl3 vb3 h3 h4
  obtain ⟨r, M, hr0, _hRu, _mapRu⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns
      (tau - 2) U u (by omega) hu
  have timeR : tau - 2 - 1 = tau - 3 := by omega
  have hr : Canonical (orbit 196 (tau - 3)) r M := by
    simpa only [timeR] using hr0
  have stepR : step (orbit 196 (tau - 3)) = orbit 196 (tau - 2) := by
    change orbit 196 (tau - 3 + 1) = orbit 196 (tau - 2)
    have time : tau - 3 + 1 = tau - 2 := by omega
    rw [time]
  have hRU := canonical_step_digits (orbit 196 (tau - 3)) (orbit 196 (tau - 2))
    M U r u hr hu stepR
  obtain ⟨a, L, ha0, _hAr, _mapAr⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns
      (tau - 3) M r (by omega) hr
  have timeA : tau - 3 - 1 = tau - 4 := by omega
  have ha : Canonical (orbit 196 (tau - 4)) a L := by
    simpa only [timeA] using ha0
  have stepA : step (orbit 196 (tau - 4)) = orbit 196 (tau - 3) := by
    change orbit 196 (tau - 4 + 1) = orbit 196 (tau - 3)
    have time : tau - 4 + 1 = tau - 3 := by omega
    rw [time]
  have hAR := canonical_step_digits (orbit 196 (tau - 4)) (orbit 196 (tau - 3))
    L M a r ha hr stepA
  obtain ⟨rend, widthR, aend, widthA, rports, aports⟩ :=
    two_incoming_three_zero_nine_five_four L M U
      (columnSum a L) (columnSum r M) (columnSum u U)
      (NormalizationBridge.canonical_admissible _ _ _ ha)
      (NormalizationBridge.canonical_admissible _ _ _ hr)
      hAR.width hRU.width hAR.columns hRU.columns hU u0 u1 u2 u3 u4
  have rmem := actual_prefix_mem (tau - 3) M r (by omega) hr
  have amem := actual_prefix_mem (tau - 4) L a (by omega) ha
  exact ⟨original, h3, h4,
    v, U, hv, stepV, hVQ, retainedV, vmem, qdigits,
    u, U, hu, stepU, hUV, retainedU, umem, vdigits, rfl, rfl, hU,
    v3, vl4, vb4, v4, vl5, vb5, u3, ul4, ub4, u4, ul5, ub5,
    r, M, hr, stepR, hRU, rmem,
    a, L, ha, stepA, hAR, amem, by omega, by omega,
    rend, widthR, aend, widthA, rports, aports⟩

theorem actual_12117117_ancestry
    (tau H : Nat) (d : Nat → Nat)
    (ht : 105 ≤ tau) (hcan : Canonical (orbit 196 tau) d H)
    (hprefix : wordPrefix (columnSum d H) 3 = [12,1,17])
    (h3 : columnSum d H 3 = 1) (h4 : columnSum d H 4 = 17) :
    Actual12117117Ancestry tau H d :=
  retain_existing_12117117 tau H d ht
    (actual_12117_ancestry tau H d ht hcan hprefix) h3 h4

#print axioms Actual12117117Ancestry
#print axioms retain_existing_12117117
#print axioms actual_12117117_ancestry
end Direct196Nongrowth.TwoEntryActualSeventeenAncestry
