import Lean
import P196.Actual196NongrowthAdjacency.OneTenNineFourthIncoming
import P196.Actual196NongrowthAdjacency.FiveNineZeroStrongFourth
import P196.Actual196FourteenSourceNineReturnSlice03

/-! SOURCE_ONLY_UNCOMPILED. Refines the SAME entire accepted B349 ReturnAt
when the supplied actual row has fourth10. All five old witnesses and every
old conjunct remain literal. The final neutral11/12 selection uses the already
accepted generic fourth profile and strong zero-third fourth bound. -/
namespace P196.Actual196NongrowthAdjacency.ThreeFourNineTenSelectedReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196FourteenSourceNineReturnSlice

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

macro "b349TenPrivate[" n:ident "]" : term =>
  pure <| Lean.mkIdent <| Lean.mkPrivateNameCore
    `P196.Direct196Overflow.BThreeFourNineReturn
    (`Direct196Overflow.BThreeFourNineReturn ++ n.getId)

macro "oneTenPrivate[" n:ident "]" : term =>
  pure <| Lean.mkIdent <| Lean.mkPrivateNameCore
    `P196.Actual196NongrowthAdjacency.OneTenNineFourthIncoming
    (`P196.Actual196NongrowthAdjacency.OneTenNineFourthIncoming ++ n.getId)

private abbrev growing_emission := b349TenPrivate[growing_emission]
private abbrev prefix_three_four := b349TenPrivate[prefix_three_four]
private abbrev fourth_profile := oneTenPrivate[fourth_profile]

private theorem nongrowing_fourth_cell
    (q : Nat → Nat) (K y a b : Nat)
    (hadm : Admissible K q) (hK : 4 ≤ K)
    (ho : carry q K = 0) (hlo : carry q 3 = a) (hhi : carry q (K-3) = b)
    (hout : nextColumns q K 3 = y)
    (hy1 : 1 ≤ y) (hy17 : y ≤ 17) (hy9 : y ≠ 9) (ha : a < 2) :
    q 3 = 10*b+(y-a)/2 ∧ carry q (K-4) = (y-a)%2 ∧ carry q 4 = b := by
  have reverse := (folded_carry_transition q K 3 (by omega) hadm.2.2.2.1).2
  rw [show K-1-3=K-4 by omega,hhi] at reverse
  have emitted := folded_emission_no_overflow q K 3 (by omega) hadm.2.2.2.1 ho
  rw [show K-1-3=K-4 by omega,hout,hlo] at emitted
  change y = SevenColumn.lowDigit (q 3) a +
    SevenColumn.lowDigit (q 3) (carry q (K-4)) at emitted
  have bounded := hadm.2.2.1 3 (by omega)
  have bit := carry_bounded q K hadm.2.2.1 (K-4) (Nat.sub_le K 4)
  obtain ⟨source,port,forward⟩ :=
    nongrowing_inverse_unique y (q 3) a b (carry q (K-4))
      hy1 hy17 hy9 (by omega) ha (by omega) reverse.symm emitted
  refine ⟨source,port,?_⟩
  change SevenColumn.carry (q 3) (carry q 3) = b
  rw [hlo]
  exact forward

private theorem rounded_fourth_values (c : Nat) (hc : c < 2) :
    10+(2+9*c-1)/2 = 10+5*c ∧ (2+9*c-1)%2 = 1-c ∧
    (10+5*c-0)/2 = 5+2*c ∧ (10+5*c-0)%2 = c ∧
    (5+2*c-1)/2 = 2+c ∧ (5+2*c-1)%2 = 0 := by
  rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;> decide

def ReturnAtTen (t n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 3=[3,4,9] ∧
  8≤n ∧ 6≤t ∧
  ∃ r R s S u U v V w W c z f,
    Canonical (orbit 196 (t-1)) r R ∧ 7≤R ∧ R+1=n ∧
    nextWidth (columnSum r R) R=n ∧
    (∀ i, i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=1 ∧ wordPrefix (columnSum r R) 3=[12,1,17] ∧
    c<2 ∧ carry (columnSum r R) 1=1 ∧ carry (columnSum r R) 2=0 ∧
    carry (columnSum r R) 3=1 ∧ carry (columnSum r R) (R-1)=0 ∧
    carry (columnSum r R) (R-2)=1 ∧ carry (columnSum r R) (R-3)=c ∧
    columnSum d n 3=7+c+(columnSum r R 3+1)%10 ∧
    7≤columnSum d n 3 ∧ columnSum d n 3≤17 ∧
    Canonical (orbit 196 (t-2)) s S ∧ 7≤S ∧ S=R ∧
    nextWidth (columnSum s S) S=R ∧
    (∀ i, i<R → nextColumns (columnSum s S) S i=columnSum r R i) ∧
    carry (columnSum s S) S=0 ∧ wordPrefix (columnSum s S) 3=[6,0,18] ∧
    carry (columnSum s S) 1=0 ∧ carry (columnSum s S) 2=0 ∧
    carry (columnSum s S) 3=1 ∧ carry (columnSum s S) (S-1)=0 ∧
    carry (columnSum s S) (S-2)=1 ∧ carry (columnSum s S) (S-3)=1 ∧
    Canonical (orbit 196 (t-3)) u U ∧ 7≤U ∧ U=S ∧
    nextWidth (columnSum u U) U=S ∧
    (∀ i, i<S → nextColumns (columnSum u U) U i=columnSum s S i) ∧
    carry (columnSum u U) U=0 ∧ wordPrefix (columnSum u U) 3=[3,0,9] ∧
    carry (columnSum u U) 1=0 ∧ carry (columnSum u U) 2=0 ∧
    carry (columnSum u U) 3=0 ∧ carry (columnSum u U) (U-1)=0 ∧
    carry (columnSum u U) (U-2)=0 ∧ carry (columnSum u U) (U-3)=0 ∧
    Canonical (orbit 196 (t-4)) v V ∧ 7≤V ∧ V=U ∧
    nextWidth (columnSum v V) V=U ∧
    (∀ i, i<U → nextColumns (columnSum v V) V i=columnSum u U i) ∧
    carry (columnSum v V) V=0 ∧ wordPrefix (columnSum v V) 3=[1,10,9] ∧
    carry (columnSum v V) 1=0 ∧ carry (columnSum v V) 2=1 ∧
    carry (columnSum v V) 3=1 ∧ carry (columnSum v V) (V-1)=1 ∧
    carry (columnSum v V) (V-2)=0 ∧ carry (columnSum v V) (V-3)=0 ∧
    Canonical (orbit 196 (t-5)) w W ∧ 6≤W ∧ W+1=V ∧
    nextWidth (columnSum w W) W=V ∧
    (∀ i, i<V → nextColumns (columnSum w W) W i=columnSum v V i) ∧
    carry (columnSum w W) W=1 ∧ z<2 ∧ f<2 ∧ z≤f ∧
    wordPrefix (columnSum w W) 3=[10,18,9*z] ∧
    carry (columnSum w W) 1=1 ∧ carry (columnSum w W) 2=1 ∧
    carry (columnSum w W) 3=z ∧ carry (columnSum w W) (W-1)=1 ∧
    carry (columnSum w W) (W-2)=z ∧ carry (columnSum w W) (W-3)=f ∧
    columnSum d n 3 = 10 ∧
    wordPrefix (columnSum r R) 4 = [12,1,17,2+9*c] ∧ carry (columnSum r R) 4 = c ∧
    wordPrefix (columnSum s S) 4 = [6,0,18,10+5*c] ∧ carry (columnSum s S) 4 = 1 ∧
    carry (columnSum s S) (S-4) = 1-c ∧
    wordPrefix (columnSum u U) 4 = [3,0,9,5+2*c] ∧ carry (columnSum u U) 4 = 0 ∧
    carry (columnSum u U) (U-4) = c ∧
    wordPrefix (columnSum v V) 4 = [1,10,9,2+c] ∧ carry (columnSum v V) 4 = 0 ∧
    carry (columnSum v V) (V-4) = 0 ∧
    z = 1 ∧ f = 1 ∧
    wordPrefix (columnSum w W) 4 = [10,18,9,11+c] ∧ carry (columnSum w W) 4 = 1 ∧
    W+2 = n ∧ W < n ∧
    ∃ e : Nat, e ≤ 1 ∧ e = carry (columnSum w W) (W-4) ∧
      (columnSum w W 3+e)/10 = 1 ∧
      columnSum v V 3 = (columnSum w W 3+1)%10+(9+1)%10

theorem actual196_three_four_nine_ten_selected_return
    (t n : Nat) (d : Nat → Nat)
    (hd : Canonical (orbit 196 t) d n)
    (hp : wordPrefix (columnSum d n) 4 = [3,4,9,10]) :
    ReturnAtTen t n d := by
  have prefix3 := first_three_of_four (columnSum d n) 3 4 9 10 hp
  have currentFourth : columnSum d n 3 = 10 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) hp
  have returned := Direct196Overflow.BThreeFourNineReturn.actual_three_four_nine_return
    t n d hd prefix3
  obtain ⟨hcanon0,hprefix3,hwidth0,htime0,r,R,s,S,u,U,
      v,V,w,W,c,z,f,hr,hR,hRn,
      hrwidth,hrjoin,hrgrow,hrprefix,hc,hrl1,hrl2,hrl3,hrh1,hrh2,
      hrh3,hemit0,hfourMin,hfourMax,hs,hS,hSR,hswidth,hsjoin,hsng,
      hsprefix,hsl1,hsl2,hsl3,hsh1,hsh2,hsh3,hu,hU,hUS,
      huwidth,hujoin,hung,huprefix,hul1,hul2,hul3,huh1,huh2,huh3,
      hv,hV,hVU,hvwidth,hvjoin,hvng,hvprefix,hvl1,hvl2,hvl3,
      hvh1,hvh2,hvh3,hw,hW,hWV,hwwidth,hwjoin,hwgrow,hz,
      hf,hzf,hwprefix,hwl1,hwl2,hwl3,hwh1,hwh2,hwh3⟩ := returned
  have radm : Admissible R (columnSum r R) := canonical_admissible _ _ _ hr
  have sadm : Admissible S (columnSum s S) := canonical_admissible _ _ _ hs
  have uadm : Admissible U (columnSum u U) := canonical_admissible _ _ _ hu
  have vadm : Admissible V (columnSum v V) := canonical_admissible _ _ _ hv
  have wadm : Admissible W (columnSum w W) := canonical_admissible _ _ _ hw
  have r2 : columnSum r R 2 = 17 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) hrprefix
  have outR : nextColumns (columnSum r R) R 3 = 8+2 :=
    (hrjoin 3 (by omega)).trans currentFourth
  have upperR : carry (columnSum r R) (R-3+1) = 1 := by
    rw [show R-3+1=R-2 by omega]
    exact hrh2
  obtain ⟨rFourth,rLow4⟩ :=
    growing_actual_interior_balance (columnSum r R) R 3 8 2 1 radm
      (by decide) (by omega) hrgrow (by decide) (by decide) (by decide)
      (by simpa using r2) hrl3 upperR outR
  rw [hrh3] at rFourth rLow4
  change carry (columnSum r R) 4 = c at rLow4
  have rPrefix4 := prefix_three_four (columnSum r R) 12 1 17 hrprefix
  rw [rFourth] at rPrefix4
  obtain ⟨roundS,portS,roundU,portU,roundV,portV⟩ := rounded_fourth_values c hc
  have outS : nextColumns (columnSum s S) S 3 = 2+9*c :=
    (hsjoin 3 (by omega)).trans rFourth
  obtain ⟨sRaw,sPortRaw,sLow4⟩ :=
    nongrowing_fourth_cell (columnSum s S) S (2+9*c) 1 1 sadm
      (by omega) hsng hsl3 hsh3 outS (by omega) (by omega) (by omega) (by decide)
  have sRaw' : columnSum s S 3 = 10+(2+9*c-1)/2 := by
    simpa only [Nat.mul_one] using sRaw
  have sFourth := sRaw'.trans roundS
  have sUpper4 := sPortRaw.trans portS
  have sPrefix4 := prefix_three_four (columnSum s S) 6 0 18 hsprefix
  rw [sFourth] at sPrefix4
  have outU : nextColumns (columnSum u U) U 3 = 10+5*c :=
    (hujoin 3 (by omega)).trans sFourth
  obtain ⟨uRaw,uPortRaw,uLow4⟩ :=
    nongrowing_fourth_cell (columnSum u U) U (10+5*c) 0 0 uadm
      (by omega) hung hul3 huh3 outU (by omega) (by omega) (by omega) (by decide)
  have uRaw' : columnSum u U 3 = (10+5*c-0)/2 := by
    simpa only [Nat.mul_zero,Nat.zero_add] using uRaw
  have uFourth := uRaw'.trans roundU
  have uUpper4 := uPortRaw.trans portU
  have uPrefix4 := prefix_three_four (columnSum u U) 3 0 9 huprefix
  rw [uFourth] at uPrefix4
  have outV : nextColumns (columnSum v V) V 3 = 5+2*c :=
    (hvjoin 3 (by omega)).trans uFourth
  obtain ⟨vRaw,vPortRaw,vLow4⟩ :=
    nongrowing_fourth_cell (columnSum v V) V (5+2*c) 1 0 vadm
      (by omega) hvng hvl3 hvh3 outV (by omega) (by omega) (by omega) (by decide)
  have vRaw' : columnSum v V 3 = (5+2*c-1)/2 := by
    simpa only [Nat.mul_zero,Nat.zero_add] using vRaw
  have vFourth := vRaw'.trans roundV
  have vUpper4 := vPortRaw.trans portV
  have vPrefix4 := prefix_three_four (columnSum v V) 1 10 9 hvprefix
  rw [vFourth] at vPrefix4
  have h3W : 3 < W := by omega
  have w2 : columnSum w W 2 = 9*z :=
    congrArg (fun xs : List Nat => xs.getD 2 0) hwprefix
  obtain ⟨e,edef⟩ : ∃ e : Nat, e = carry (columnSum w W) (W-4) := ⟨_,rfl⟩
  have eBound : e ≤ 1 := edef.symm ▸
    carry_bounded (columnSum w W) W wadm.2.2.1 (W-4) (Nat.sub_le W 4)
  have wLowRaw : carry (columnSum w W) 4 = (columnSum w W 3+z)/10 := by
    change (columnSum w W 3+carry (columnSum w W) 3)/10 =
      (columnSum w W 3+z)/10
    rw [hwl3]
  have reverse : f = (columnSum w W 3+e)/10 := by
    have h := (folded_carry_transition (columnSum w W) W 3 h3W wadm.2.2.2.1).2
    simpa only [show W-1-3=W-4 by omega,hwh3,←edef] using h
  have emitted : columnSum v V 3 =
      (columnSum w W 3+z)%10+(9*z+f)%10 := by
    have h := growing_emission (columnSum w W) W 3 wadm (by decide) h3W hwgrow
    simpa only [Nat.reduceSub,hwl3,hwh3,w2,hwjoin 3 (by omega)] using h
  obtain ⟨_currentBound,casesFourth⟩ :=
    fourth_profile (columnSum w W 3) z f e (columnSum v V 3)
      (wadm.2.2.1 3 h3W) (by omega) (by omega) eBound (by omega) reverse emitted
  have normal : columnSum w W 3 = columnSum v V 3+9*f ∧
      carry (columnSum w W) 4 = f := by
    rcases casesFourth with ordinary | exceptional
    · exact ⟨ordinary.2.1,wLowRaw.trans ordinary.2.2.1⟩
    · have bad := exceptional.1
      omega
  have wFourthRaw := normal.1
  have wLow4Raw := normal.2
  have zOne : z = 1 := by
    by_cases zero : z = 0
    · have zeroPrefix : wordPrefix (columnSum w W) 3 = [10,18,0] := by
        simpa only [zero,Nat.mul_zero] using hwprefix
      have large :=
        P196.Actual196NongrowthAdjacency.FiveNineZeroStrongFourth.actual196_ten_eighteen_zero_fourth_ge_fourteen
          (t-5) W w hw zeroPrefix
      omega
    · omega
  have fOne : f = 1 := by omega
  have wFourth : columnSum w W 3 = 11+c := by omega
  have wLow4 : carry (columnSum w W) 4 = 1 := by simpa only [fOne] using wLow4Raw
  have wPrefix4 : wordPrefix (columnSum w W) 4 = [10,18,9,11+c] := by
    have hp4 := prefix_three_four (columnSum w W) 10 18 (9*z) hwprefix
    simpa only [zOne,Nat.mul_one,wFourth] using hp4
  have wTerminal : (columnSum w W 3+e)/10 = 1 := by
    simpa only [fOne] using reverse.symm
  have normalizedEmission : columnSum v V 3 =
      (columnSum w W 3+1)%10+(9+1)%10 := by
    simpa only [zOne,fOne,Nat.mul_one] using emitted
  exact ⟨hcanon0,hprefix3,hwidth0,htime0,r,R,s,S,u,U,
    v,V,w,W,c,z,f,hr,hR,hRn,
    hrwidth,hrjoin,hrgrow,hrprefix,hc,hrl1,hrl2,hrl3,hrh1,hrh2,
    hrh3,hemit0,hfourMin,hfourMax,hs,hS,hSR,hswidth,hsjoin,hsng,
    hsprefix,hsl1,hsl2,hsl3,hsh1,hsh2,hsh3,hu,hU,hUS,
    huwidth,hujoin,hung,huprefix,hul1,hul2,hul3,huh1,huh2,huh3,
    hv,hV,hVU,hvwidth,hvjoin,hvng,hvprefix,hvl1,hvl2,hvl3,
    hvh1,hvh2,hvh3,hw,hW,hWV,hwwidth,hwjoin,hwgrow,hz,
    hf,hzf,hwprefix,hwl1,hwl2,hwl3,hwh1,hwh2,hwh3,
    currentFourth,rPrefix4,rLow4,sPrefix4,sLow4,sUpper4,uPrefix4,uLow4,uUpper4,
    vPrefix4,vLow4,vUpper4,zOne,fOne,wPrefix4,wLow4,by omega,by omega,
    e,eBound,edef,wTerminal,normalizedEmission⟩

end P196.Actual196NongrowthAdjacency.ThreeFourNineTenSelectedReturn

#print axioms P196.Actual196NongrowthAdjacency.ThreeFourNineTenSelectedReturn.actual196_three_four_nine_ten_selected_return
