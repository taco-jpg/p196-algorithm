import P196.Direct196Overflow.BSixteenThirteenEightPlusReturn

/-! SOURCE_ONLY_UNCOMPILED.
The actual439 row with fourth3 cannot use its accepted growing1399 arm.
The whole previous439 history and SAME earlier witness body are retained. -/
namespace P196.Direct196Nongrowth.Earlier000FourThreeNineFourthFlat
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection OverflowCarryNormalization
open Agent107.FoldedTransducer
open _root_.Direct196Overflow.BSixteenThirteenTripleReturn (TwoOneThirteenEarlierAt)
open _root_.Direct196Overflow.BSixteenThirteenEightPlusReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

/-- The original delayed third-nine contribution already contributes nine. -/
theorem growing_nine_third_fourth_lower
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (hK : 4 ≤ K)
    (hGrow : carry q K = 1) (hThird : q 2 = 9)
    (hBack : carry q (K-3) = 0) :
    9 ≤ nextColumns q K 3 := by
  have hDelay : extended q K (K-3) = 9 := by
    simpa only [Nat.sub_sub,Nat.reduceAdd,hThird,hBack,Nat.add_zero,Nat.reduceMod] using
      folded_delay_update q K 2 (by omega) ha.2.2.2.1
  have hEmit := folded_emission_overflow q K 3 (by omega) hGrow
  rw [hDelay] at hEmit
  omega

/-- The SAME accepted earlier row is flat when the actual439 fourth coefficient is three. -/
theorem actual_four_three_nine_fourth_three_flat
    (t n : Nat) (d : Nat → Nat)
    (hd : Canonical (orbit 196 t) d n)
    (hp : wordPrefix (columnSum d n) 4 = [4,3,9,3]) :
    (Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 3=[4,3,7+2*1] ∧
  1<2 ∧ 6≤n ∧ 4≤t ∧ ∃ (v : Nat → Nat) (V : Nat),
    Canonical (orbit 196 (t-1)) v V ∧ Admissible V (columnSum v V) ∧
    6≤V ∧ nextWidth (columnSum v V) V=n ∧
    (∀ i,i<n → nextColumns (columnSum v V) V i=columnSum d n i) ∧
    ((V=n ∧ carry (columnSum v V) V=0 ∧
      carry (columnSum v V) 1=0 ∧ carry (columnSum v V) (V-1)=0 ∧
      carry (columnSum v V) 2=0 ∧ carry (columnSum v V) (V-2)=1 ∧
      carry (columnSum v V) (V-3)=1 ∧
      actualState V (columnSum v V) 1=⟨0,0,0,-1,true⟩ ∧
      actualState V (columnSum v V) 2=⟨0,0,1,-1,true⟩ ∧
      ((1=0 ∧ wordPrefix (columnSum v V) 3=[2,1,13] ∧
        carry (columnSum v V) 3=1 ∧
        actualState V (columnSum v V) 3=⟨0,1,1,-1,true⟩ ∧
        TwoOneThirteenEarlierAt (t-1) V 0 v) ∨
       (1=1 ∧ wordPrefix (columnSum v V) 3=[2,1,9] ∧
        carry (columnSum v V) 3=0 ∧
        actualState V (columnSum v V) 3=⟨0,0,1,-1,true⟩) ∨
       (1=1 ∧ wordPrefix (columnSum v V) 3=[2,1,14] ∧
        carry (columnSum v V) 3=1 ∧
        actualState V (columnSum v V) 3=⟨0,1,1,-1,true⟩ ∧
        TwoOneThirteenEarlierAt (t-1) V 1 v))) ∨
     (V+1=n ∧ carry (columnSum v V) V=1 ∧ 1=1 ∧
      wordPrefix (columnSum v V) 3=[13,9,9] ∧
      carry (columnSum v V) 1=1 ∧ carry (columnSum v V) (V-1)=0 ∧
      carry (columnSum v V) 2=1 ∧ carry (columnSum v V) (V-2)=0 ∧
      carry (columnSum v V) 3=1 ∧ carry (columnSum v V) (V-3)=0 ∧
      actualState V (columnSum v V) 1=⟨1,1,0,3,true⟩ ∧
      actualState V (columnSum v V) 2=⟨1,1,0,9,true⟩ ∧
      actualState V (columnSum v V) 3=⟨1,1,0,9,true⟩))) ∧
    ∃ v V, (Canonical (orbit 196 (t-1)) v V ∧ Admissible V (columnSum v V) ∧
    6≤V ∧ nextWidth (columnSum v V) V=n ∧
    (∀ i,i<n → nextColumns (columnSum v V) V i=columnSum d n i) ∧
    ((V=n ∧ carry (columnSum v V) V=0 ∧
      carry (columnSum v V) 1=0 ∧ carry (columnSum v V) (V-1)=0 ∧
      carry (columnSum v V) 2=0 ∧ carry (columnSum v V) (V-2)=1 ∧
      carry (columnSum v V) (V-3)=1 ∧
      actualState V (columnSum v V) 1=⟨0,0,0,-1,true⟩ ∧
      actualState V (columnSum v V) 2=⟨0,0,1,-1,true⟩ ∧
      ((1=0 ∧ wordPrefix (columnSum v V) 3=[2,1,13] ∧
        carry (columnSum v V) 3=1 ∧
        actualState V (columnSum v V) 3=⟨0,1,1,-1,true⟩ ∧
        TwoOneThirteenEarlierAt (t-1) V 0 v) ∨
       (1=1 ∧ wordPrefix (columnSum v V) 3=[2,1,9] ∧
        carry (columnSum v V) 3=0 ∧
        actualState V (columnSum v V) 3=⟨0,0,1,-1,true⟩) ∨
       (1=1 ∧ wordPrefix (columnSum v V) 3=[2,1,14] ∧
        carry (columnSum v V) 3=1 ∧
        actualState V (columnSum v V) 3=⟨0,1,1,-1,true⟩ ∧
        TwoOneThirteenEarlierAt (t-1) V 1 v))) ∨
     (V+1=n ∧ carry (columnSum v V) V=1 ∧ 1=1 ∧
      wordPrefix (columnSum v V) 3=[13,9,9] ∧
      carry (columnSum v V) 1=1 ∧ carry (columnSum v V) (V-1)=0 ∧
      carry (columnSum v V) 2=1 ∧ carry (columnSum v V) (V-2)=0 ∧
      carry (columnSum v V) 3=1 ∧ carry (columnSum v V) (V-3)=0 ∧
      actualState V (columnSum v V) 1=⟨1,1,0,3,true⟩ ∧
      actualState V (columnSum v V) 2=⟨1,1,0,9,true⟩ ∧
      actualState V (columnSum v V) 3=⟨1,1,0,9,true⟩))) ∧
      V = n ∧ carry (columnSum v V) V = 0 := by
  have hp3 : wordPrefix (columnSum d n) 3 = [4,3,7+2*1] := by
    have h := congrArg (fun xs : List Nat => xs.take 3) hp
    change wordPrefix (columnSum d n) 3 = [4,3,9] at h
    exact h
  have hOld := previous_four_three_seven_plus t n 1 d (by decide) hd hp3
  have hKeep := hOld
  have hn6 := hOld.2.2.2.1
  obtain ⟨v,V,hBody⟩ := hOld.2.2.2.2.2
  have hBodyKeep := hBody
  obtain ⟨_hCanV,haV,hV6,_hWidth,hMap,hModes⟩ := hBody
  rcases hModes with hFlat | hGrowing
  · exact ⟨hKeep,v,V,hBodyKeep,hFlat.1,hFlat.2.1⟩
  · obtain ⟨_hGrowingWidth,hGrow,_hOne,hSource,
      _hLow1,_hBack1,_hLow2,_hBack2,_hLow3,hBack3,_hStates⟩ := hGrowing
    have hThird : columnSum v V 2 = 9 :=
      congrArg (fun xs : List Nat => xs.getD 2 0) hSource
    have hFourth : columnSum d n 3 = 3 :=
      congrArg (fun xs : List Nat => xs.getD 3 0) hp
    have hLower := growing_nine_third_fourth_lower
      (columnSum v V) V haV (by omega) hGrow hThird hBack3
    rw [hMap 3 (by omega),hFourth] at hLower
    exact False.elim (by omega)

#print axioms growing_nine_third_fourth_lower
#print axioms actual_four_three_nine_fourth_three_flat
end P196.Direct196Nongrowth.Earlier000FourThreeNineFourthFlat
