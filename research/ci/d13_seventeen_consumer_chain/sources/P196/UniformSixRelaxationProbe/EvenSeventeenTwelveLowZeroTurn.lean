import P196.UniformSixRelaxationProbe.EvenEightTwelveComplementTurn

/-! A local reduction of the seventeen-start ten-row word.
Only the first observed coefficient and its own high carry are replaced.
All inward coefficients and inlets remain shared. The accepted original
depth contradiction is reused through the checked import alias; no global
altered Fields stream or hidden temporal period is constructed. -/
namespace UniformSixRelaxationProbe.EvenSeventeenTwelveLowZeroTurn
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree
open UniformSixRelaxationProbe.EvenEightTwelveComplementStencil

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def reducedCoefficient (A : Nat → Nat → Nat) (i d : Nat) : Nat :=
  if i=0 then if d=1 then 8 else A i d else A i d

def reducedHigh (H : Nat → Nat → Nat) (i d : Nat) : Nat :=
  if i=0 then if d=1 then 0 else H i d else H i d

private theorem inward_four (v k : Nat)
    (hl : 0=(v+k)/10) (he : 12=7+(v+1)%10) : v=4 := by
  have hv : v≤9 := by omega
  by_cases hv9 : v=9
  · simp only [hv9] at he
    omega
  · have hlt : v+1<10 := by omega
    rw [Nat.mod_eq_of_lt hlt] at he
    omega

/-- Replacing the first observed17 by8 preserves the complete local stencil.
No coefficient at depth2 or deeper is replaced. -/
theorem seventeen_reduction_rules
    (A L H : Nat → Nat → Nat) (r : DeepRules A L H)
    (h0 : A 0 1=17) (h1 : A 1 1=12) (b0 : L 0 1=0) :
    DeepRules (reducedCoefficient A) L (reducedHigh H) := by
  have hhigh : H 0 1=1 := by
    have hh : H 0 1=(A 0 1+H 0 0)/10 :=
      r.high 0 (by decide) 1 (by decide) (by decide)
    have hb : H 0 0≤1 := (r.bounds 0 (by decide) 0).2.2
    rw [h0] at hh
    omega
  have hv : A 0 2=4 := by
    have hl : L 0 1=(A 0 2+L 0 2)/10 :=
      r.low 0 (by decide) 1 (by decide) (by decide)
    have he : A 1 1=(A 0 1+L 0 1)%10+(A 0 2+H 0 1)%10 :=
      r.even 0 (by decide) (by decide) 1 (by decide) (by decide)
    rw [b0] at hl
    simp only [h0,h1,b0,hhigh] at he
    exact inward_four _ _ hl he
  have hinner : H 0 2=0 := by
    have hh : H 0 2=(A 0 2+H 0 1)/10 :=
      r.high 0 (by decide) 2 (by decide) (by decide)
    simpa only [hv,hhigh] using hh
  constructor
  · intro i hi d
    by_cases hi0 : i=0
    · subst i
      by_cases hd1 : d=1
      · subst d
        change 8≤18 ∧ L 0 1≤1 ∧ 0≤1
        exact ⟨by decide,(r.bounds 0 (by decide) 1).2.1,by decide⟩
      · simpa only [reducedCoefficient,reducedHigh,
          if_pos (show (0:Nat)=0 from rfl),if_neg hd1]
          using r.bounds 0 (by decide) d
    · simpa only [reducedCoefficient,reducedHigh,if_neg hi0]
        using r.bounds i hi d
  · intro i hi d hd hd4
    have hn : d+1≠1 := by omega
    simpa only [reducedCoefficient,if_neg hn,ite_self]
      using r.low i hi d hd hd4
  · intro i hi d hd hd4
    by_cases hi0 : i=0
    · subst i
      by_cases hd1 : d=1
      · subst d
        change 0=(8+H 0 0)/10
        have hb : H 0 0≤1 := (r.bounds 0 (by decide) 0).2.2
        omega
      · by_cases hd2 : d=2
        · subst d
          change H 0 2=(A 0 2+0)/10
          rw [hinner,hv]
        · have hp : d-1≠1 := by omega
          simpa only [reducedCoefficient,reducedHigh,
            if_pos (show (0:Nat)=0 from rfl),if_neg hd1,if_neg hp]
            using r.high 0 (by decide) d hd hd4
    · simpa only [reducedCoefficient,reducedHigh,if_neg hi0]
        using r.high i hi d hd hd4
  · intro i hi he d hd hd5
    have hs : i+1≠0 := by omega
    by_cases hi0 : i=0
    · subst i
      by_cases hd1 : d=1
      · subst d
        change A 1 1=(8+L 0 1)%10+(A 0 2+0)%10
        rw [h1,b0,hv]
      · have hn : d+1≠1 := by omega
        simpa only [reducedCoefficient,reducedHigh,
          if_pos (show (0:Nat)=0 from rfl),
          if_neg (show (0:Nat)+1≠0 by decide),if_neg hd1,if_neg hn]
          using r.even 0 (by decide) (by decide) d hd hd5
    · simpa only [reducedCoefficient,reducedHigh,if_neg hi0,if_neg hs]
        using r.even i hi he d hd hd5
  · intro i hi ho d hd hd5
    have hi0 : i≠0 := by omega
    have hs : i+1≠0 := by omega
    simpa only [reducedCoefficient,reducedHigh,if_neg hi0,if_neg hs]
      using r.odd i hi ho d hd hd5
  · intro i hi
    simpa only [reducedCoefficient,if_neg (show (6:Nat)≠1 by decide),ite_self]
      using r.low_five i hi
  · intro i hi
    simpa only [reducedCoefficient,reducedHigh,
      if_neg (show (5:Nat)≠1 by decide),if_neg (show (4:Nat)≠1 by decide),ite_self]
      using r.high_five i hi
  · change A 1 6=(A 0 6+L 0 6)%10+(A 0 7+H 0 6)%10
    exact r.even_zero_six
  · change A 2 6=(A 1 6+L 1 6)%10+(A 1 6+H 1 5)%10
    exact r.odd_one_six

/-- The new observed word has the identical inward contradiction after the
single-site reduction. The imported Arithmetic03 proof is not repeated. -/
theorem seventeen_stencil_excluded
    (A L H : Nat → Nat → Nat) (r : DeepRules A L H)
    (values : A 0 1=17 ∧ A 1 1=12 ∧ A 2 1=5 ∧ A 3 1=9 ∧
      A 4 1=0 ∧ A 5 1=0 ∧ A 6 1=0 ∧ A 7 1=7 ∧ A 8 1=15 ∧ A 9 1=5)
    (inlets : L 0 1=0 ∧ L 1 1=0 ∧ L 2 1=1 ∧ L 3 1=1 ∧
      L 4 1=0 ∧ L 5 1=0 ∧ L 6 1=0 ∧ L 7 1=1 ∧ L 8 1=0) : False := by
  have rr := seventeen_reduction_rules A L H r values.1 values.2.1 inlets.1
  refine UniformSixRelaxationProbe.EvenEightTwelveComplementTurn.importedDepthImpossible
    (reducedCoefficient A) L (reducedHigh H)
    ⟨rr.bounds,rr.low,rr.high,rr.even,rr.odd⟩ ?_ inlets (depth_five_gap _ _ _ rr)
  rcases values with ⟨_h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
  exact ⟨rfl,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩

/-- The seventeen-start exclusion on one actual field. Source rows0..8
supply all bounds; the terminal coefficient at row9 may be at T. -/
theorem no_even_seventeen_twelve_five_nine_zero_zero_zero_seven_fifteen_five {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+9≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+9 → origin u+7≤c)
    (hz0 : Fields.column E t (c-1)=17)
    (hz1 : Fields.column E (t+1) (c-1)=12)
    (hz2 : Fields.column E (t+2) (c-1)=5)
    (hz3 : Fields.column E (t+3) (c-1)=9)
    (hz4 : Fields.column E (t+4) (c-1)=0)
    (hz5 : Fields.column E (t+5) (c-1)=0)
    (hz6 : Fields.column E (t+6) (c-1)=0)
    (hz7 : Fields.column E (t+7) (c-1)=7)
    (hz8 : Fields.column E (t+8) (c-1)=15)
    (hz9 : Fields.column E (t+9) (c-1)=5)
    (hlow0 : Fields.inlet E t (c-1)=0)
    (hlow1 : Fields.inlet E (t+1) (c-1)=0)
    (hlow2 : Fields.inlet E (t+2) (c-1)=1)
    (hlow3 : Fields.inlet E (t+3) (c-1)=1)
    (hlow4 : Fields.inlet E (t+4) (c-1)=0)
    (hlow5 : Fields.inlet E (t+5) (c-1)=0)
    (hlow6 : Fields.inlet E (t+6) (c-1)=0)
    (hlow7 : Fields.inlet E (t+7) (c-1)=1)
    (hlow8 : Fields.inlet E (t+8) (c-1)=0) : False := by
  exact seventeen_stencil_excluded
    (fun i d => Fields.column E (t+i) (c-d))
    (fun i d => Fields.inlet E (t+i) (c-d))
    (fun i d => Fields.high E (t+i) (c-d))
    (fields_deep_rules E h t c ht hc heven ho)
    ⟨hz0,hz1,hz2,hz3,hz4,hz5,hz6,hz7,hz8,hz9⟩
    ⟨hlow0,hlow1,hlow2,hlow3,hlow4,hlow5,hlow6,hlow7,hlow8⟩

/-- The same finite exclusion for the original First228 stream. -/
theorem first228_no_even_seventeen_twelve_five_nine_zero_zero_zero_seven_fifteen_five
    (Q : Nat → List Nat) (h : First228 Q) (t c : Nat)
    (hc : c+2<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+9 → origin u+7≤c)
    (hz0 : SpatialFourRigidity.column Q t (c-1)=17)
    (hz1 : SpatialFourRigidity.column Q (t+1) (c-1)=12)
    (hz2 : SpatialFourRigidity.column Q (t+2) (c-1)=5)
    (hz3 : SpatialFourRigidity.column Q (t+3) (c-1)=9)
    (hz4 : SpatialFourRigidity.column Q (t+4) (c-1)=0)
    (hz5 : SpatialFourRigidity.column Q (t+5) (c-1)=0)
    (hz6 : SpatialFourRigidity.column Q (t+6) (c-1)=0)
    (hz7 : SpatialFourRigidity.column Q (t+7) (c-1)=7)
    (hz8 : SpatialFourRigidity.column Q (t+8) (c-1)=15)
    (hz9 : SpatialFourRigidity.column Q (t+9) (c-1)=5)
    (hlow0 : Fields.inlet (edge228 Q) t (c-1)=0)
    (hlow1 : Fields.inlet (edge228 Q) (t+1) (c-1)=0)
    (hlow2 : Fields.inlet (edge228 Q) (t+2) (c-1)=1)
    (hlow3 : Fields.inlet (edge228 Q) (t+3) (c-1)=1)
    (hlow4 : Fields.inlet (edge228 Q) (t+4) (c-1)=0)
    (hlow5 : Fields.inlet (edge228 Q) (t+5) (c-1)=0)
    (hlow6 : Fields.inlet (edge228 Q) (t+6) (c-1)=0)
    (hlow7 : Fields.inlet (edge228 Q) (t+7) (c-1)=1)
    (hlow8 : Fields.inlet (edge228 Q) (t+8) (c-1)=0) : False := by
  exact no_even_seventeen_twelve_five_nine_zero_zero_zero_seven_fifteen_five
    (edge228 Q) (First228Fields.first228_column_laws Q h (t+9)) t c
    (Nat.le_refl _) hc heven ho
    hz0 hz1 hz2 hz3 hz4 hz5 hz6 hz7 hz8 hz9
    hlow0 hlow1 hlow2 hlow3 hlow4 hlow5 hlow6 hlow7 hlow8

#print axioms seventeen_reduction_rules
#print axioms seventeen_stencil_excluded
#print axioms no_even_seventeen_twelve_five_nine_zero_zero_zero_seven_fifteen_five
#print axioms first228_no_even_seventeen_twelve_five_nine_zero_zero_zero_seven_fifteen_five
end UniformSixRelaxationProbe.EvenSeventeenTwelveLowZeroTurn
