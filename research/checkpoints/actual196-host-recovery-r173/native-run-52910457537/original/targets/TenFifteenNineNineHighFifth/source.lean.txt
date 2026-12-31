import Lean.PrivateName
import P196.Actual196TwoFourteenOuterMiddleRows
import P196.Actual196TwoFourteenPZeroAOneElevenNine

/-! Exact incoming continuation of actual1015997/8. The accepted exceptional
nine classifier and accepted actual5714 exclusion are reused directly. -/
namespace P196.Actual196NongrowthAdjacency.TenFifteenNineNineHighFifth
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196TwoFourteenOuterAncestry Actual196TwoFourteenPZeroAOne
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "outerMiddlePrivate[" n:ident "]" : term => do
  let supplier := `P196.Actual196TwoFourteenOuterMiddleRows
  let declaration := `Actual196TwoFourteenOuterAncestry ++ n.getId
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier declaration)).raw⟩

private theorem nine_lower_one (a n : Nat) (ha : a<19) (hn : n<2)
    (back : (a+n)/10=1) (emit : 9=(a+1)%10+(a+n)%10) :
    a=14 ∧ n=0 := by omega

private theorem last_source (X x y E n : Nat) (hX : X=7 ∨ X=8)
    (hE : E<19) (hx : x<2) (hn : n<2)
    (back : SevenColumn.carry E n=y)
    (emit : X=lowDigit E x+lowDigit E n) : E=10*y+(X-x)/2 := by
  exact (nongrowing_inverse_unique X E x y n
    (by rcases hX with rfl | rfl <;> decide)
    (by rcases hX with rfl | rfl <;> decide)
    (by rcases hX with rfl | rfl <;> decide) hE hx hn back emit).1

theorem ten_fifteen_nine_nine_fifth_sources
    (X : Nat) (hX : X=7 ∨ X=8) (s : List Nat)
    (raw : NoOverflow [10,15,9,9,X] s 0 0) :
    s=[5,7,9,9,10+X/2] ∨
    s=[5,7,9,14,10+(X-1)/2] ∨
    s=[5,7,14,14,(X-1)/2] := by
  obtain ⟨A,p,s1,hs0,hA,hp,hy0,hv0,tail0⟩ := nongrowing_uncons raw
  obtain ⟨aEq,pEq,_⟩ := nongrowing_inverse_unique 10 A 0 0 p
    (by decide) (by decide) (by decide) hA (by decide) hp hy0 hv0
  have A5 : A=5 := by simpa using aEq
  have p0 : p=0 := by simpa using pEq
  subst A
  subst p
  change NoOverflow [15,9,9,X] s1 0 0 at tail0
  obtain ⟨B,q,s2,hs1,hB,hq,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨bEq,qEq,_⟩ := nongrowing_inverse_unique 15 B 0 0 q
    (by decide) (by decide) (by decide) hB (by decide) hq hy1 hv1
  have B7 : B=7 := by simpa using bEq
  have q1 : q=1 := by simpa using qEq
  subst B
  subst q
  change NoOverflow [9,9,X] s2 0 1 at tail1
  obtain ⟨C,r,s3,hs2,hC,hr,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have middle := nine_lower_zero_upper_one_cases C r hC hr hy2 hv2
  rcases middle with ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩
  · change NoOverflow [9,X] s3 0 1 at tail2
    obtain ⟨D,z,s4,hs3,hD,hz,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
    have fourth := nine_lower_zero_upper_one_cases D z hD hz hy3 hv3
    rcases fourth with ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩
    · change NoOverflow [X] s4 0 1 at tail3
      obtain ⟨E,n,s5,hs4,hE,hn,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
      have last := last_source X 0 1 E n hX hE (by decide) hn hy4 hv4
      have Eeq : E=10+X/2 := by simpa using last
      subst E
      cases tail4
      exact Or.inl (by simp [hs0,hs1,hs2,hs3,hs4])
    · change NoOverflow [X] s4 1 1 at tail3
      obtain ⟨E,n,s5,hs4,hE,hn,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
      have last := last_source X 1 1 E n hX hE (by decide) hn hy4 hv4
      have Eeq : E=10+(X-1)/2 := by simpa using last
      subst E
      cases tail4
      exact Or.inr (Or.inl (by rw [hs0,hs1,hs2,hs3,hs4]))
  · change NoOverflow [9,X] s3 1 1 at tail2
    obtain ⟨D,z,s4,hs3,hD,hz,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
    obtain ⟨rfl,rfl⟩ := nine_lower_one D z hD hz hy3 hv3
    change NoOverflow [X] s4 1 0 at tail3
    obtain ⟨E,n,s5,hs4,hE,hn,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
    have last := last_source X 1 0 E n hX hE (by decide) hn hy4 hv4
    have Eeq : E=(X-1)/2 := by simpa using last
    subst E
    cases tail4
    exact Or.inr (Or.inr (by simp [hs0,hs1,hs2,hs3,hs4]))

def IncomingHistory (t L X : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d L ∧
  wordPrefix (columnSum d L) 5=[10,15,9,9,X] ∧ (X=7 ∨ X=8) ∧
  ∃ e K,
    Canonical (orbit 196 (t-1)) e K ∧ K=L ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=0 ∧
    NoOverflow [10,15,9,9,X] (wordPrefix (columnSum e K) 5) 0 0 ∧
    (wordPrefix (columnSum e K) 5=[5,7,9,9,10+X/2] ∨
     wordPrefix (columnSum e K) 5=[5,7,9,14,13])

theorem actual_ten_fifteen_nine_nine_high_fifth_incoming
    (t L X : Nat) (d : Nat → Nat) (hL : 5≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=[10,15,9,9,X])
    (choice : X=7 ∨ X=8) : IncomingHistory t L X d := by
  have currentAd := canonical_admissible _ _ _ can
  have head := congrArg (fun s : List Nat => s.getD 0 0) word
  have fifth := congrArg (fun s : List Nat => s.getD 4 0) word
  change columnSum d L 0=10 at head
  change columnSum d L 4=X at fifth
  have wider : 6≤L := by
    by_cases room : 6≤L
    · exact room
    · have mirror := currentAd.2.2.2.1 0 (by omega)
      rw [show L-1-0=4 by omega,head,fifth] at mirror
      omega
  have ht := actual_width_four_positive t L d (by omega) can
  obtain ⟨e,K,oldCan,next,map⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht can
  let q := columnSum e K
  have ad : Admissible K q := canonical_admissible _ _ _ oldCan
  change nextWidth q K=L at next
  have maximum : nextWidth q K≤K+1 := by unfold nextWidth; split <;> omega
  have oldRoom : 5≤K := by omega
  have image : wordPrefix (nextColumns q K) 5=[10,15,9,9,X] := by
    change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
      nextColumns q K 3,nextColumns q K 4]=[10,15,9,9,X]
    rw [map 0 (by omega),map 1 (by omega),map 2 (by omega),
      map 3 (by omega),map 4 (by omega)]
    exact word
  have mode := outerMiddlePrivate[five_forward_nongrowing] 10 15 9 9 X 9 0
    (by decide) (by decide) (ten_fifteen_growing_impossible 9 9 X)
    q K ad oldRoom image
  have join : K=L := by simpa [nextWidth,mode] using next
  have raw := nongrowing_prefix q K 5 [10,15,9,9,X] ad oldRoom mode image
  have source := ten_fifteen_nine_nine_fifth_sources X choice _ raw
  refine ⟨can,word,choice,e,K,oldCan,join,next,map,mode,raw,?_⟩
  rcases source with first | second | dead
  · exact Or.inl first
  · have eq : 10+(X-1)/2=13 := by rcases choice with rfl | rfl <;> decide
    exact Or.inr (by simpa only [eq] using second)
  · have short := congrArg (List.take 3) dead
    change wordPrefix q 3=[5,7,14] at short
    exact False.elim (actual_five_seven_fourteen_impossible (t-1) K e
      (by omega) oldCan short)

#print axioms ten_fifteen_nine_nine_fifth_sources
#print axioms actual_ten_fifteen_nine_nine_high_fifth_incoming
end P196.Actual196NongrowthAdjacency.TenFifteenNineNineHighFifth

