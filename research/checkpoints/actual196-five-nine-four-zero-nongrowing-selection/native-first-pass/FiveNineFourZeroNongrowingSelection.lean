import P196.Actual196FourteenSourceEighteenZeroReturnStructure
import P196.Actual196BSecondNongrowingRootOneNongrowingUniqueness

/-! Exact nongrowing half of the actual H=[5,9,4,0,*] incoming obligation.
All supplied actual rows, widths and maps are retained. No inverse search.
SOURCE_ONLY until the corresponding native receipt records all three passes. -/
namespace P196.Actual196NongrowthAdjacency.FiveNineFourZeroNongrowingSelection
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem nongrowing_five_nine_four_zero_source
    (s : List Nat) (h : NoOverflow [5,9,4,0] s 0 0) :
    s=[2,14,11,9] := by
  obtain ⟨A,B,C,D,p,q,j,n,hs,hA,hB,hC,hD,hp,hq,hj,hn,
    hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
    nongrowing_four_view 5 9 4 0 s h
  obtain ⟨first,port,_low⟩ := nongrowing_inverse_unique 5 A 0 0 p
    (by decide) (by decide) (by decide) hA (by decide) hp hy0 hv0
  have A2 : A=2 := by simpa using first
  have p1 : p=1 := by simpa using port
  rcases A2 with rfl
  rcases p1 with rfl
  change 9=lowDigit B 0+lowDigit B q at hv1
  have second : (B=9 ∨ B=14) ∧ q=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    omega
  rcases second with ⟨hBcase,rfl⟩
  rcases hBcase with rfl | rfl
  · change 4=lowDigit C 0+lowDigit C j at hv2
    have third : C=12 ∧ j=0 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
      omega
    rcases third with ⟨rfl,rfl⟩
    change 0=lowDigit D 1+lowDigit D n at hv3
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
    omega
  · change 4=lowDigit C 1+lowDigit C j at hv2
    have third : C=11 ∧ j=1 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
      omega
    rcases third with ⟨rfl,rfl⟩
    change 0=lowDigit D 1+lowDigit D n at hv3
    have fourth : D=9 ∧ n=1 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
      omega
    rcases fourth with ⟨rfl,rfl⟩
    exact hs

def SameNongrowingFour (t L K : Nat) (d e : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d L ∧
  Canonical (orbit 196 (t-1)) e K ∧ K=L ∧ 4≤K ∧
  nextWidth (columnSum e K) K=L ∧
  (∀ i,i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
  DecimalDigits.carry (columnSum e K) K=0 ∧
  wordPrefix (columnSum d L) 4=[5,9,4,0]

private theorem four_entries (q : Nat → Nat) (A B C D : Nat)
    (h : wordPrefix q 4=[A,B,C,D]) :
    q 0=A ∧ q 1=B ∧ q 2=C ∧ q 3=D := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) h
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) h
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) h
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) h
  exact ⟨h0,h1,h2,h3⟩

theorem same_nongrowing_four_selected
    (t L K : Nat) (d e : Nat → Nat)
    (history : SameNongrowingFour t L K d e) :
    SameNongrowingFour t L K d e ∧
    wordPrefix (columnSum e K) 4=[2,14,11,9] ∧
    NoOverflow [5,9,4,0] (wordPrefix (columnSum e K) 4) 0 0 ∧
    DecimalDigits.carry (columnSum e K) 4=1 ∧
    DecimalDigits.carry (columnSum e K) (K-4)=1 := by
  have keep := history
  obtain ⟨_can,oldCan,join,room,next,map,mode,word⟩ := history
  let q := columnSum e K
  have ad : Admissible K q := canonical_admissible _ _ _ oldCan
  have image := (image_four q K L d (by omega) map).trans word
  have relation := nongrowing_prefix q K 4 [5,9,4,0] ad room mode image
  have source := nongrowing_five_nine_four_zero_source _ relation
  obtain ⟨q0,q1,q2,q3⟩ := four_entries q 2 14 11 9 source
  have low4 : DecimalDigits.carry q 4=1 := by
    change (q 3+(q 2+(q 1+(q 0+0)/10)/10)/10)/10=1
    rw [q0,q1,q2,q3]
  have bit := DecimalDigits.carry_bounded q K ad.2.2.1 (K-4) (by omega)
  have target := (four_entries (columnSum d L) 5 9 4 0 word).2.2.2
  have low3 : DecimalDigits.carry q 3=1 := by
    change (q 2+(q 1+(q 0+0)/10)/10)/10=1
    rw [q0,q1,q2]
  have emission := folded_emission_no_overflow q K 3 (by omega) ad.2.2.2.1 mode
  rw [show K-1-3=K-4 by omega,map 3 (by omega),target,q3,low3] at emission
  have upper4 : DecimalDigits.carry q (K-4)=1 := by omega
  exact ⟨keep,source,relation,low4,upper4⟩

private theorem fifth_choice (T X n : Nat)
    (hX : X≤18) (hn : n<2) (reverse : (X+n)/10=1)
    (emission : T=(X+1)%10+(X+n)%10) (target : T=9 ∨ T=14) :
    (T=9 ∧ X=14 ∧ n=0) ∨ (T=14 ∧ X=16 ∧ n=1) := by
  omega

theorem same_nongrowing_fifth_selected
    (t L K : Nat) (d e : Nat → Nat)
    (history : SameNongrowingFour t L K d e)
    (fifth : columnSum d L 4=9 ∨ columnSum d L 4=14) :
    SameNongrowingFour t L K d e ∧
    wordPrefix (columnSum e K) 4=[2,14,11,9] ∧
    ((columnSum d L 4=9 ∧ columnSum e K 4=14 ∧
       DecimalDigits.carry (columnSum e K) (K-5)=0) ∨
     (columnSum d L 4=14 ∧ columnSum e K 4=16 ∧
       DecimalDigits.carry (columnSum e K) (K-5)=1)) := by
  obtain ⟨keep,source,_relation,low4,upper4⟩ :=
    same_nongrowing_four_selected t L K d e history
  obtain ⟨_can,oldCan,join,room,_next,map,mode,_word⟩ := history
  let q := columnSum e K
  have ad : Admissible K q := canonical_admissible _ _ _ oldCan
  have wide : 5≤K := by
    by_cases enough : 5≤K
    · exact enough
    · have K4 : K=4 := by omega
      obtain ⟨q0,_q1,_q2,q3⟩ := four_entries q 2 14 11 9 source
      have mirror := ad.2.2.2.1 0 (by omega)
      rw [show K-1-0=3 by omega,q0,q3] at mirror
      omega
  have bit := DecimalDigits.carry_bounded q K ad.2.2.1 (K-5) (by omega)
  have reverse := (folded_carry_transition q K 4 (by omega) ad.2.2.2.1).2
  rw [show K-1-4=K-5 by omega,upper4] at reverse
  have emission := folded_emission_no_overflow q K 4 (by omega) ad.2.2.2.1 mode
  rw [show K-1-4=K-5 by omega,map 4 (by omega),low4] at emission
  have selection := fifth_choice (columnSum d L 4) (q 4)
    (DecimalDigits.carry q (K-5)) (ad.2.2.1 4 (by omega))
    (by omega) reverse.symm emission fifth
  exact ⟨keep,source,selection⟩

#print axioms nongrowing_five_nine_four_zero_source
#print axioms same_nongrowing_four_selected
#print axioms same_nongrowing_fifth_selected
end P196.Actual196NongrowthAdjacency.FiveNineFourZeroNongrowingSelection
