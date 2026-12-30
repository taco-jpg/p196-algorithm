import Lean.PrivateName
import P196.Direct196Overflow.BThreeFourTenSaturated
import P196.Actual196FourteenSourceEighteenZeroReturnStructure
import P196.Actual196FourteenSourceNineReturnSlice02

/-! SOURCE_ONLY_UNCOMPILED.
Exact fourth-coordinate cuts for the A111 ancestry.
Existing inverse, eighteen, growing balance and actual [3,4] profile
theorems are consumed directly. No accepted proof is copied.
-/
namespace P196.Direct196Nongrowth.Earlier000AOneOneOneBoundaryCuts
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn (NoOverflow OverflowTail lowDigit)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

local macro "a111BoundaryTen[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let space := `Direct196Overflow.BTenEighteenZeroNineReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

/-- Convert the original digit equations to the already accepted NgCell API. -/
private theorem a111BoundaryEighteenZero (a z : Nat)
    (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 0)
    (hv : 18 = lowDigit a 0 + lowDigit a z) :
    a = 9 ∧ z = 0 ∧ SevenColumn.carry a 0 = 0 := by
  have hCell : a111BoundaryTen[NgCell] a 0 0 18 (SevenColumn.carry a 0) z := by
    change a ≤ 18 ∧ SevenColumn.carry a 0 ≤ 1 ∧ z ≤ 1 ∧
      SevenColumn.carry a 0 = (a+0)/10 ∧ 0 = (a+z)/10 ∧
      18+10*(SevenColumn.carry a 0+0) = 2*a+0+z
    have hMod0 := Nat.mod_add_div (a+0) 10
    have hModZ := Nat.mod_add_div (a+z) 10
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy hv ⊢
    omega
  obtain ⟨hA,hLow,hZ⟩ := a111BoundaryTen[ng_zero_zero_eighteen]
    a (SevenColumn.carry a 0) z hCell
  exact ⟨hA,hZ,hLow⟩

theorem nongrowing_fourteen_eight_eighteen_sources
    (c : Nat) (s : List Nat) (hc : c < 2)
    (h : NoOverflow [14,8,18,6+9*c] s 0 0) :
    s = [7,4,9,3+4*c] := by
  obtain ⟨u0,n0,s0,hs0,hu0,hn0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨hValue0,hBack0,hLow0⟩ := nongrowing_inverse_unique 14 u0 0 0 n0
    (by decide) (by decide) (by decide) hu0 (by decide) hn0 hy0 hv0
  have hP0 : u0 = 7 := by simpa using hValue0
  have hN0 : n0 = 0 := by simpa using hBack0
  rw [hLow0,hN0] at tail0
  obtain ⟨u1,n1,s1,hs1,hu1,hn1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨hValue1,hBack1,hLow1⟩ := nongrowing_inverse_unique 8 u1 0 0 n1
    (by decide) (by decide) (by decide) hu1 (by decide) hn1 hy1 hv1
  have hP1 : u1 = 4 := by simpa using hValue1
  have hN1 : n1 = 0 := by simpa using hBack1
  rw [hLow1,hN1] at tail1
  obtain ⟨u2,n2,s2,hs2,hu2,hn2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨hP2,hN2,hLow2⟩ := a111BoundaryEighteenZero u2 n2 hu2 hn2 hy2 hv2
  rw [hLow2,hN2] at tail2
  obtain ⟨u3,n3,s3,hs3,hu3,hn3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨hValue3,_hBack3,_hLow3⟩ :=
    nongrowing_inverse_unique (6+9*c) u3 0 0 n3
      (by omega) (by omega) (by omega) hu3 (by decide) hn3 hy3 hv3
  have hP3 : u3 = 3+4*c := by omega
  cases tail3
  rw [hs0,hs1,hs2,hs3,hP0,hP1,hP2,hP3]

theorem nongrowing_seven_four_nine_sources
    (c : Nat) (s : List Nat) (hc : c < 2)
    (h : NoOverflow [7,4,9,3+4*c] s 0 0) :
    s = [3,12,4,1+2*c] ∨ s = [3,12,9,1+2*c] := by
  obtain ⟨u0,n0,s0,hs0,hu0,hn0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨hValue0,hBack0,hLow0⟩ := nongrowing_inverse_unique 7 u0 0 0 n0
    (by decide) (by decide) (by decide) hu0 (by decide) hn0 hy0 hv0
  have hP0 : u0 = 3 := by simpa using hValue0
  have hN0 : n0 = 1 := by simpa using hBack0
  rw [hLow0,hN0] at tail0
  obtain ⟨u1,n1,s1,hs1,hu1,hn1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨hValue1,hBack1,hLow1⟩ := nongrowing_inverse_unique 4 u1 0 1 n1
    (by decide) (by decide) (by decide) hu1 (by decide) hn1 hy1 hv1
  have hP1 : u1 = 12 := by simpa using hValue1
  have hN1 : n1 = 0 := by simpa using hBack1
  rw [hLow1,hN1] at tail1
  obtain ⟨u2,n2,s2,hs2,hu2,hn2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have hCases :
      (u2 = 4 ∧ n2 = 0 ∧ SevenColumn.carry u2 1 = 0) ∨
      (u2 = 9 ∧ n2 = 0 ∧ SevenColumn.carry u2 1 = 1) := by
    have hy := hy2
    have hv := hv2
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy hv ⊢
    omega
  rcases hCases with ⟨hP2,hN2,hLow2⟩ | ⟨hP2,hN2,hLow2⟩
  · rw [hLow2,hN2] at tail2
    obtain ⟨u3,n3,s3,hs3,hu3,hn3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
    obtain ⟨hValue3,_hBack3,_hLow3⟩ :=
      nongrowing_inverse_unique (3+4*c) u3 0 0 n3
        (by omega) (by omega) (by omega) hu3 (by decide) hn3 hy3 hv3
    have hP3 : u3 = 1+2*c := by omega
    cases tail3
    exact Or.inl (by rw [hs0,hs1,hs2,hs3,hP0,hP1,hP2,hP3])
  · rw [hLow2,hN2] at tail2
    obtain ⟨u3,n3,s3,hs3,hu3,hn3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
    obtain ⟨hValue3,_hBack3,_hLow3⟩ :=
      nongrowing_inverse_unique (3+4*c) u3 1 0 n3
        (by omega) (by omega) (by omega) hu3 (by decide) hn3 hy3 hv3
    have hP3 : u3 = 1+2*c := by omega
    cases tail3
    exact Or.inr (by rw [hs0,hs1,hs2,hs3,hP0,hP1,hP2,hP3])

theorem nongrowing_twelve_eighteen_nine_sources
    (c : Nat) (s : List Nat) (hc : c < 2)
    (h : NoOverflow [12,18,9,10+2*c] s 0 0) :
    s = [6,9,4,15+c] := by
  obtain ⟨u0,n0,s0,hs0,hu0,hn0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨hValue0,hBack0,hLow0⟩ := nongrowing_inverse_unique 12 u0 0 0 n0
    (by decide) (by decide) (by decide) hu0 (by decide) hn0 hy0 hv0
  have hP0 : u0 = 6 := by simpa using hValue0
  have hN0 : n0 = 0 := by simpa using hBack0
  rw [hLow0,hN0] at tail0
  obtain ⟨u1,n1,s1,hs1,hu1,hn1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨hP1,hN1,hLow1⟩ := a111BoundaryEighteenZero u1 n1 hu1 hn1 hy1 hv1
  rw [hLow1,hN1] at tail1
  obtain ⟨u2,n2,s2,hs2,hu2,hn2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨hP2,hN2,hLow2⟩ := nine_zero_ports u2 n2 hu2 hn2 hy2 hv2
  rw [hLow2,hN2] at tail2
  obtain ⟨u3,n3,s3,hs3,hu3,hn3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨hValue3,_hBack3,_hLow3⟩ :=
    nongrowing_inverse_unique (10+2*c) u3 0 1 n3
      (by omega) (by omega) (by omega) hu3 (by decide) hn3 hy3 hv3
  have hP3 : u3 = 15+c := by omega
  cases tail3
  rw [hs0,hs1,hs2,hs3,hP0,hP1,hP2,hP3]

theorem growing_six_nine_four_high_impossible
    (v : Nat) (s : List Nat) (hv : 12 ≤ v)
    (h : OverflowTail [9,4,v] s 15 1 1) : False := by
  obtain ⟨A,a,_s1,_hs1,hA,ha,hyA,hvA,tail1⟩ := overflow_uncons h
  obtain ⟨B,b,_s2,_hs2,hB,hb,hyB,hvB,tail2⟩ := overflow_uncons tail1
  obtain ⟨C,c,_s3,_hs3,_hC,hc,hyC,hvC,_tail3⟩ := overflow_uncons tail2
  obtain ⟨hValueA,hLowA⟩ := growing_source_balance 6 3 1 A a b
    (by decide) (by decide) (by decide) hA ha hb hyA hvA hyB
  have hyB' : SevenColumn.carry (3+9*a) b = a := by
    simpa only [hValueA] using hyB
  have hvB' : 3+1 = lowDigit B a + lowDigit (3+9*a) b := by
    rw [hLowA,hValueA] at hvB
    exact hvB
  obtain ⟨hValueB,hLowB⟩ := growing_source_balance 3 1 a B b c
    (by decide) (by decide) ha hB hb hc hyB' hvB' hyC
  have hyC' : SevenColumn.carry (1+9*b) c = b := by
    simpa only [hValueB] using hyC
  have hvC' : v = lowDigit C b + lowDigit (1+9*b) c := by
    rw [hLowA,hLowB,hValueB] at hvC
    exact hvC
  have hBound := growing_output_bounds 1 b v C c hb hc hyC' hvC'
  omega

theorem actual_six_nine_four_high_impossible
    (t L v : Nat) (d : Nat → Nat)
    (hL : 6 ≤ L) (hv : 12 ≤ v)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [6,9,4,v]) : False := by
  obtain ⟨e,K,he,hKL,_hWidth,_hMap,_hFlat,hNo⟩ :=
    actual_nongrowing_four_relation t L 6 9 4 v d (by omega) hd hp (by
      intro q K ha hK hImage
      exact short_forward_nongrowing 6 [9,4,v] (by decide) (by decide)
        (fun s h => growing_six_nine_four_high_impossible v s hv h)
        q K ha (by simpa using hK) hImage)
  obtain ⟨u0,n0,s0,hs0,hu0,hn0,hy0,hv0,tail0⟩ := nongrowing_uncons hNo
  obtain ⟨hValue0,hBack0,hLow0⟩ := nongrowing_inverse_unique 6 u0 0 0 n0
    (by decide) (by decide) (by decide) hu0 (by decide) hn0 hy0 hv0
  have hP0 : u0 = 3 := by simpa using hValue0
  have hN0 : n0 = 0 := by simpa using hBack0
  rw [hLow0,hN0] at tail0
  obtain ⟨u1,n1,s1,hs1,hu1,hn1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨hP1,hN1,hLow1⟩ := nine_zero_ports u1 n1 hu1 hn1 hy1 hv1
  rw [hLow1,hN1] at tail1
  obtain ⟨u2,n2,s2,hs2,hu2,hn2,hy2,hv2,_tail2⟩ := nongrowing_uncons tail1
  obtain ⟨hValue2,_hBack2,_hLow2⟩ := nongrowing_inverse_unique 4 u2 0 1 n2
    (by decide) (by decide) (by decide) hu2 (by decide) hn2 hy2 hv2
  have hP2 : u2 = 12 := by simpa using hValue2
  have hSource : wordPrefix (columnSum e K) 4 = u0 :: u1 :: u2 :: s2 := by
    rw [hs0,hs1,hs2]
  have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hSource
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hSource
  have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) hSource
  change columnSum e K 0 = u0 at h0
  change columnSum e K 1 = u1 at h1
  change columnSum e K 2 = u2 at h2
  obtain ⟨_earlier,r,R,_canR,_adR,_roomR,_oneR,_widthR,_shapeR,_smallerR,
    _nextR,_maps,a,c,f,_ha,_hc,_hf,_aPos,_cPos,_fPos,_source2,_lows,_fars,
    _emit2,_emit3,_reverse,profiles⟩ :=
    P196.Actual196NongrowthAdjacency.ThreeFourUniformIncoming.actual196_three_four_growing_profile
      (t-1) K e he (by omega) (h0.trans hP0) (h1.trans hP1)
  rcases profiles with ⟨hThird,_⟩ | ⟨hThird,_⟩ | ⟨hThird,_⟩ <;> omega

theorem actual_twelve_eighteen_nine_small_fourth_impossible
    (t L c : Nat) (d : Nat → Nat)
    (hL : 6 ≤ L) (hc : c < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [12,18,9,10+2*c]) : False := by
  obtain ⟨e,K,he,hKL,_hWidth,_hMap,_hFlat,hNo⟩ :=
    actual_nongrowing_four_relation t L 12 18 9 (10+2*c) d (by omega) hd hp (by
      intro q K ha _hK hImage
      have hHead := congrArg (fun xs : List Nat => xs.getD 0 0) hImage
      change nextColumns q K 0 = 12 at hHead
      exact forward_head_gt_ten_nongrowing q K ha (by omega))
  have hSource := nongrowing_twelve_eighteen_nine_sources c
    (wordPrefix (columnSum e K) 4) hc hNo
  exact actual_six_nine_four_high_impossible (t-1) K (15+c) e
    (by omega) (by omega) he hSource

#print axioms nongrowing_fourteen_eight_eighteen_sources
#print axioms nongrowing_seven_four_nine_sources
#print axioms nongrowing_twelve_eighteen_nine_sources
#print axioms growing_six_nine_four_high_impossible
#print axioms actual_six_nine_four_high_impossible
#print axioms actual_twelve_eighteen_nine_small_fourth_impossible
end P196.Direct196Nongrowth.Earlier000AOneOneOneBoundaryCuts
