import Lean.PrivateName
import P196.Actual196NongrowthAdjacency.OneFiveTenTenNineGrowingHistory
import P196.Actual196NongrowthAdjacency.OneFiveTenTenFourNineExclusion

/-! SOURCE_ONLY_UNCOMPILED.
The SAME b=0 source from the shared1510109 history is forced to grow
from an earlier row; c=u=0, and its current sixth is at most12.
All original parent fields and both remaining inner bits are retained.
The existing standalone15101049 proof is imported, not reconstructed. -/
namespace P196.Actual196NongrowthAdjacency.OneFiveTenTenNineBZeroRestriction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneLowFourStepMode
open P196.Actual196NongrowthAdjacency.OneFiveTenTenNineGrowingHistory
set_option autoImplicit false
set_option Elab.async false

macro "sharedOld[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.OneFiveTenTenFourNineExclusion
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (supplier ++ n.getId))).raw⟩
macro "sharedBand[" n:ident "]" : term => do
  let supplier := `P196.Actual196BandP1EscapeRestriction
  let ns := `Actual196BandP1EscapeRestriction
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (ns ++ n.getId))).raw⟩
macro "sharedTerminal[" n:ident "]" : term => do
  let supplier := `P196.Actual196BandP1TerminalHistories
  let ns := `Actual196BandP1TerminalHistories
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (ns ++ n.getId))).raw⟩
macro "sharedCap[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.OneFiveElevenThirteenFiveExclusion
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (supplier ++ n.getId))).raw⟩

private theorem last_unique_word
    (V x y : Nat) (s : List Nat)
    (positive : 1≤V) (upper : V≤17) (notNine : V≠9) (hx : x<2)
    (no : NoOverflow [V] s x y) : s=[10*y+(V-x)/2] := by
  obtain ⟨A,z,r,whole,hA,hz,reverse,image,tail⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons no
  have value := (nongrowing_inverse_unique V A x y z
    positive upper notNine hA hx hz reverse image).1
  cases tail
  rw [whole,value]

private theorem bzero_four_view
    (c : Nat) (hc : c<2) (p s : List Nat)
    (no : NoOverflow ([10,4,6,4+9*c]++p) s 0 0) :
    ∃ r, s=[5,2,3,2+4*c]++r ∧ NoOverflow p r 0 c := by
  have choices : c=0 ∨ c=1 := by omega
  rcases choices with rfl | rfl
  · exact sharedOld[ten_four_six_four_view] p s no
  · exact sharedOld[ten_four_six_thirteen_view] p s no

private theorem bzero_middle_four_view
    (c : Nat) (hc : c<2) (p s : List Nat)
    (no : NoOverflow ([5,2,3,2+4*c]++p) s 0 0) :
    ∃ r, s=[2,11,1,1+2*c]++r ∧ NoOverflow p r 0 0 := by
  have choices : c=0 ∨ c=1 := by omega
  rcases choices with rfl | rfl
  · exact sharedOld[five_two_three_two_view] p s no
  · exact sharedOld[five_two_three_six_view] p s no

private theorem bzero_last_four_view
    (c : Nat) (hc : c<2) (p s : List Nat)
    (no : NoOverflow ([2,11,1,1+2*c]++p) s 0 0) :
    ∃ r, s=[1,5,10,10+c]++r ∧ NoOverflow p r 1 0 := by
  have choices : c=0 ∨ c=1 := by omega
  rcases choices with rfl | rfl
  · exact sharedOld[two_eleven_one_one_view] p s no
  · exact sharedOld[two_eleven_one_three_view] p s no

private theorem bzero_first_five
    (c u : Nat) (hc : c<2) (hu : u<2) (s : List Nat)
    (no : NoOverflow [10,4,6,4+9*c,5+9*u] s 0 0) :
    s=[5,2,3,2+4*c,2+5*u+10*c] := by
  obtain ⟨r,whole,tail⟩ := bzero_four_view c hc [5+9*u] s no
  have last := last_unique_word (5+9*u) 0 c r
    (by omega) (by omega) (by omega) (by decide) tail
  have value : 10*c+(5+9*u-0)/2=2+5*u+10*c := by omega
  rw [whole,last,value] <;> rfl

private theorem bzero_middle_five
    (c u : Nat) (hc : c<2) (hu : u<2) (s : List Nat)
    (no : NoOverflow [5,2,3,2+4*c,2+5*u+10*c] s 0 0) :
    s=[2,11,1,1+2*c,1+2*u+5*c] := by
  obtain ⟨r,whole,tail⟩ :=
    bzero_middle_four_view c hc [2+5*u+10*c] s no
  have last := last_unique_word (2+5*u+10*c) 0 0 r
    (by omega) (by omega) (by omega) (by decide) tail
  have value : 10*0+(2+5*u+10*c-0)/2=1+2*u+5*c := by omega
  rw [whole,last,value] <;> rfl

private theorem bzero_last_five
    (c u : Nat) (hc : c<2) (hu : u<2) (s : List Nat)
    (no : NoOverflow [2,11,1,1+2*c,1+2*u+5*c] s 0 0) :
    s=[1,5,10,10+c,u+2*c] := by
  obtain ⟨r,whole,tail⟩ := bzero_last_four_view c hc [1+2*u+5*c] s no
  have last := last_unique_word (1+2*u+5*c) 1 0 r
    (by omega) (by omega) (by omega) (by decide) tail
  have value : 10*0+(1+2*u+5*c-1)/2=u+2*c := by omega
  rw [whole,last,value] <;> rfl

private theorem one_five_ten_ten_fifth_floor
    (V : Nat) (s : List Nat)
    (tail : OverflowTail [5,10,10,V] s 10 1 1) : 3≤V := by
  obtain ⟨A,z,_s1,_list1,hA,hz,outer,second,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail
  obtain ⟨C,u,_s2,_list2,hC,hu,reverseA,third,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail1
  obtain ⟨D,v,_s3,_list3,hD,hv,reverseC,fourth,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail2
  obtain ⟨E,w,_s4,_list4,_hE,hw,reverseD,fifth,_tail4⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail3
  have first := growing_source_balance 1 4 1 A z u
    (by decide) (by decide) (by decide) hA hz hu outer second reverseA
  rw [first.1] at reverseA
  rw [first.2,first.1] at third
  have middle := growing_source_balance 4 6 z C u v
    (by decide) (by decide) hz hC hu hv reverseA third reverseC
  rw [middle.1] at reverseC
  rw [first.2,middle.2,middle.1] at fourth
  have last := growing_source_balance 6 4 u D v w
    (by decide) (by decide) hu hD hv hw reverseC fourth reverseD
  rw [last.1] at reverseD
  rw [first.2,middle.2,last.2,last.1] at fifth
  have bound := (growing_output_bounds 4 v V E w hv hw reverseD fifth).1
  omega

private theorem actual_one_five_ten_ten_small_impossible
    (t W V : Nat) (d : Nat → Nat) (room : 6≤W) (small : V≤1)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[1,5,10,10,V]) : False := by
  have positive := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t W d (by omega) can
  have first := congrArg (fun xs : List Nat => xs.getD 0 0) word
  change columnSum d W 0=1 at first
  obtain ⟨e,K,ce,width,columns,mode⟩ :=
    actual_head_one_growing_predecessor t W d positive (by omega) can first
  have sameWidth : K+1=W := by simpa [nextWidth,mode] using width
  have image := (sharedCap[image_five] (columnSum e K) K W d (by omega) columns).trans word
  have tail := (sharedCap[head_one_five_tail] (columnSum e K) K 5 10 10 V
    (canonical_admissible _ _ _ ce) (by omega) mode image).2
  have bound := one_five_ten_ten_fifth_floor V _ tail
  omega

private theorem bzero_actual_nongrowing_impossible
    (t W c u K : Nat) (d e : Nat → Nat)
    (room : 6≤W) (hc : c<2) (hu : u<2)
    (ce : Canonical (orbit 196 (t-1)) e K) (sameK : K=W)
    (columns : ∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i)
    (mode : DecimalDigits.carry (columnSum e K) K=0)
    (word : wordPrefix (columnSum d W) 5=[10,4,6,4+9*c,5+9*u]) : False := by
  have image := (sharedCap[image_five] (columnSum e K) K W d (by omega) columns).trans word
  have noE := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
    (columnSum e K) K 5 [10,4,6,4+9*c,5+9*u]
    (canonical_admissible _ _ _ ce) (by omega) mode image
  have sourceE := bzero_first_five c u hc hu _ noE
  have fourE := congrArg (fun xs : List Nat => xs.take 4) sourceE
  change wordPrefix (columnSum e K) 4=[5,2,3,2+4*c] at fourE
  obtain ⟨f,J,cf,sameJ,_widthF,columnsF,modeF,_noFourF⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.actual_nongrowing_four_relation
      (t-1) K 5 2 3 (2+4*c) e (by omega) ce fourE
      (sharedTerminal[five_two_forward_nongrowing] 3 (2+4*c))
  have imageF := (sharedCap[image_five] (columnSum f J) J K e (by omega) columnsF).trans sourceE
  have noF := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
    (columnSum f J) J 5 [5,2,3,2+4*c,2+5*u+10*c]
    (canonical_admissible _ _ _ cf) (by omega) modeF imageF
  have sourceF := bzero_middle_five c u hc hu _ noF
  have fourF := congrArg (fun xs : List Nat => xs.take 4) sourceF
  change wordPrefix (columnSum f J) 4=[2,11,1,1+2*c] at fourF
  obtain ⟨g,N,cg,sameN,_widthG,columnsG,modeG,_noFourG⟩ :=
    Actual196BandP1TerminalHistories.actual_two_eleven_four_nongrowing_predecessor
      ((t-1)-1) J 1 (1+2*c) f (by omega) cf fourF
  have imageG := (sharedCap[image_five] (columnSum g N) N J f (by omega) columnsG).trans sourceF
  have noG := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
    (columnSum g N) N 5 [2,11,1,1+2*c,1+2*u+5*c]
    (canonical_admissible _ _ _ cg) (by omega) modeG imageG
  have sourceG := bzero_last_five c u hc hu _ noG
  have casesC : c=0 ∨ c=1 := by omega
  rcases casesC with rfl | rfl
  · have fixed : wordPrefix (columnSum g N) 5=[1,5,10,10,u] := by
      simpa only [Nat.mul_zero,Nat.add_zero] using sourceG
    exact actual_one_five_ten_ten_small_impossible
      (((t-1)-1)-1) N u g (by omega) (by omega) cg fixed
  · have fixed : wordPrefix (columnSum g N) 5=[1,5,10,11,u+2] := by
      simpa only [Nat.mul_one,Nat.reduceAdd] using sourceG
    exact sharedOld[actual_one_five_ten_eleven_small_impossible]
      (((t-1)-1)-1) N (u+2) g (by omega) (by omega) cg fixed

private theorem ten_four_second_scalar
    (A z a : Nat) (hA : A<19) (hz : z<2) (ha : a<2)
    (outer : SevenColumn.carry 9 z=1)
    (reverse : SevenColumn.carry A a=z)
    (image : 4=SevenColumn.lowDigit A 0+SevenColumn.lowDigit 9 z) :
    A=14 ∧ z=1 := by
  simp only [SevenColumn.carry] at outer reverse
  simp only [SevenColumn.lowDigit] at image
  omega

private theorem fourth_bit_zero (c : Nat) (bound : 4+9*c≤11) : c=0 := by omega
private theorem fifth_bit_zero (u : Nat) (bound : 5+9*u≤13) : u=0 := by omega

private theorem growing_bzero_sixth_profile
    (c u V : Nat) (_hc : c<2) (_hu : u<2) (s : List Nat)
    (tail : OverflowTail [4,6,4+9*c,5+9*u,V] s 9 0 1) :
    c=0 ∧ u=0 ∧ 1≤V ∧ V≤12 ∧
      ∃ a b r T, a<2 ∧ b<2 ∧ r<2 ∧ T<19 ∧
        s=[14,1+9*a,3+9*b,2+9*r,T] := by
  obtain ⟨A,z,s1,list1,hA,hz,outer,second,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail
  obtain ⟨C,a,s2,list2,hC,ha,reverseA,third,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail1
  obtain ⟨D,b,s3,list3,hD,hb,reverseC,fourth,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail2
  obtain ⟨E,r,s4,list4,hE,hr,reverseD,fifth,tail4⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail3
  obtain ⟨T,n,s5,list5,hT,hn,reverseE,sixth,tail5⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail4
  obtain ⟨aFourteen,zOne⟩ := ten_four_second_scalar A z a hA hz ha outer reverseA second
  have lowA : SevenColumn.carry A 0=1 := by rw [aFourteen] <;> decide
  rw [aFourteen,zOne] at reverseA
  rw [lowA,aFourteen] at third
  have first := growing_source_balance 5 1 1 C a b
    (by decide) (by decide) (by decide) hC ha hb reverseA third reverseC
  rw [first.1] at reverseC
  rw [lowA,first.2,first.1] at fourth
  have fourthBound := growing_output_bounds 1 a (4+9*c) D b
    ha hb reverseC fourth
  have cZero : c=0 := fourth_bit_zero c fourthBound.2
  rw [cZero] at fourth
  change 4=SevenColumn.lowDigit D a+SevenColumn.lowDigit (1+9*a) b at fourth
  have next := growing_source_balance 1 3 a D b r
    (by decide) (by decide) ha hD hb hr reverseC fourth reverseD
  rw [next.1] at reverseD
  rw [lowA,first.2,next.2,next.1] at fifth
  have fifthBound := growing_output_bounds 3 b (5+9*u) E r
    hb hr reverseD fifth
  have uZero : u=0 := fifth_bit_zero u fifthBound.2
  rw [uZero] at fifth
  change 5=SevenColumn.lowDigit E b+SevenColumn.lowDigit (3+9*b) r at fifth
  have last := growing_source_balance 3 2 b E r n
    (by decide) (by decide) hb hE hr hn reverseD fifth reverseE
  rw [last.1] at reverseE
  rw [lowA,first.2,next.2,last.2,last.1] at sixth
  have bounds := growing_output_bounds 2 r V T n hr hn reverseE sixth
  refine ⟨cZero,uZero,Nat.le_of_succ_le_succ bounds.1,bounds.2,a,b,r,T,ha,hb,hr,hT,?_⟩
  cases tail5
  rw [list1,list2,list3,list4,list5,aFourteen,first.1,next.1,last.1]

private theorem bzero_source_ports
    (q : Nat → Nat) (K a b r T : Nat)
    (ad : Admissible K q) (room : 6≤K)
    (ha : a<2) (hb : b<2) (hr : r<2)
    (mode : DecimalDigits.carry q K=1)
    (word : wordPrefix q 6=[9,14,1+9*a,3+9*b,2+9*r,T]) :
    wordPrefix (DecimalDigits.carry q) 7=[0,0,1,a,b,r,(T+r)/10] ∧
    wordPrefix (fun i => DecimalDigits.carry q (K-i)) 5=[1,1,a,b,r] := by
  have first := congrArg (fun xs : List Nat => xs.getD 0 0) word
  have second := congrArg (fun xs : List Nat => xs.getD 1 0) word
  have third := congrArg (fun xs : List Nat => xs.getD 2 0) word
  have fourth := congrArg (fun xs : List Nat => xs.getD 3 0) word
  have fifth := congrArg (fun xs : List Nat => xs.getD 4 0) word
  have sixth := congrArg (fun xs : List Nat => xs.getD 5 0) word
  change q 0=9 at first
  change q 1=14 at second
  change q 2=1+9*a at third
  change q 3=3+9*b at fourth
  change q 4=2+9*r at fifth
  change q 5=T at sixth
  have low1 : DecimalDigits.carry q 1=0 := by
    change (q 0+0)/10=0
    rw [first] <;> decide
  have low2 : DecimalDigits.carry q 2=1 := by
    change (q 1+DecimalDigits.carry q 1)/10=1
    rw [second,low1] <;> decide
  have low3 : DecimalDigits.carry q 3=a := by
    change (q 2+DecimalDigits.carry q 2)/10=a
    rw [third,low2]
    omega
  have low4 : DecimalDigits.carry q 4=b := by
    change (q 3+DecimalDigits.carry q 3)/10=b
    rw [fourth,low3]
    omega
  have low5 : DecimalDigits.carry q 5=r := by
    change (q 4+DecimalDigits.carry q 4)/10=r
    rw [fifth,low4]
    omega
  have low6 : DecimalDigits.carry q 6=(T+r)/10 := by
    change (q 5+DecimalDigits.carry q 5)/10=(T+r)/10
    rw [sixth,low5]
  have bound1 := DecimalDigits.carry_bounded q K ad.2.2.1 (K-1) (by omega)
  have bound3 := DecimalDigits.carry_bounded q K ad.2.2.1 (K-3) (by omega)
  have bound4 := DecimalDigits.carry_bounded q K ad.2.2.1 (K-4) (by omega)
  have bound5 := DecimalDigits.carry_bounded q K ad.2.2.1 (K-5) (by omega)
  have reverse0 := (folded_carry_transition q K 0 (by omega) ad.2.2.2.1).2
  have reverse2 := (folded_carry_transition q K 2 (by omega) ad.2.2.2.1).2
  have reverse3 := (folded_carry_transition q K 3 (by omega) ad.2.2.2.1).2
  have reverse4 := (folded_carry_transition q K 4 (by omega) ad.2.2.2.1).2
  simp only [Nat.sub_zero,mode,first] at reverse0
  rw [show K-1-2=K-3 by omega,third] at reverse2
  rw [show K-1-3=K-4 by omega,fourth] at reverse3
  rw [show K-1-4=K-5 by omega,fifth] at reverse4
  have high1 : DecimalDigits.carry q (K-1)=1 := by omega
  have high2 : DecimalDigits.carry q (K-2)=a := by omega
  have high3 : DecimalDigits.carry q (K-3)=b := by omega
  have high4 : DecimalDigits.carry q (K-4)=r := by omega
  constructor
  · change [0,DecimalDigits.carry q 1,DecimalDigits.carry q 2,
      DecimalDigits.carry q 3,DecimalDigits.carry q 4,DecimalDigits.carry q 5,
      DecimalDigits.carry q 6]=_
    rw [low1,low2,low3,low4,low5,low6]
  · change [DecimalDigits.carry q K,DecimalDigits.carry q (K-1),
      DecimalDigits.carry q (K-2),DecimalDigits.carry q (K-3),
      DecimalDigits.carry q (K-4)]=_
    rw [mode,high1,high2,high3,high4]

def BZeroIncoming (t W V : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K a b r T n m, Canonical (orbit 196 (t-1)) e K ∧
    6≤K ∧ K+1=W ∧ nextWidth (columnSum e K) K=W ∧
    (∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧
    a<2 ∧ b<2 ∧ r<2 ∧ T<19 ∧ n<2 ∧ m<2 ∧
    wordPrefix (columnSum e K) 6=[9,14,1+9*a,3+9*b,2+9*r,T] ∧
    wordPrefix (DecimalDigits.carry (columnSum e K)) 7=[0,0,1,a,b,r,(T+r)/10] ∧
    wordPrefix (fun i => DecimalDigits.carry (columnSum e K) (K-i)) 7=
      [1,1,a,b,r,n,m] ∧
    n=DecimalDigits.carry (columnSum e K) (K-5) ∧
    m=DecimalDigits.carry (columnSum e K) (K-6) ∧
    (T+m)/10=n ∧
    V=(T+r)%10+(2+9*r+n)%10

theorem actual_ten_four_six_positive_fifth_growing
    (t W c u V : Nat) (d : Nat → Nat)
    (room : 6≤W) (hc : c<2) (hu : u<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[10,4,6,4+9*c,5+9*u,V]) :
    c=0 ∧ u=0 ∧ 1≤V ∧ V≤12 ∧ BZeroIncoming t W V d := by
  have currentRoom : 7≤W := by
    by_cases six : W=6
    · have ad := canonical_admissible _ _ _ can
      have third := congrArg (fun xs : List Nat => xs.getD 2 0) word
      have fourth := congrArg (fun xs : List Nat => xs.getD 3 0) word
      change columnSum d W 2=6 at third
      change columnSum d W 3=4+9*c at fourth
      have mirror := ad.2.2.2.1 2 (by omega)
      rw [six] at mirror
      change columnSum d 6 2=columnSum d 6 3 at mirror
      rw [six] at third fourth
      omega
    · omega
  have positive := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t W d (by omega) can
  obtain ⟨e,K,ce,width,columns⟩ :=
    ZeroGapASecondActual.previous_columns t W d positive can
  have ad := canonical_admissible _ _ _ ce
  have maximum : nextWidth (columnSum e K) K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have sourceRoom : 6≤K := by omega
  have mode : DecimalDigits.carry (columnSum e K) K=1 := by
    by_cases zero : DecimalDigits.carry (columnSum e K) K=0
    · have sameK : K=W := by simpa [nextWidth,zero] using width
      have five := congrArg (fun xs : List Nat => xs.take 5) word
      change wordPrefix (columnSum d W) 5=[10,4,6,4+9*c,5+9*u] at five
      exact False.elim (bzero_actual_nongrowing_impossible
        t W c u K d e room hc hu ce sameK columns zero five)
    · have bit := DecimalDigits.carry_bounded (columnSum e K) K ad.2.2.1 K (Nat.le_refl K)
      omega
  have sameWidth : K+1=W := by simpa [nextWidth,mode] using width
  have image : wordPrefix (nextColumns (columnSum e K) K) 6=
      [10,4,6,4+9*c,5+9*u,V] := by
    change [nextColumns (columnSum e K) K 0,nextColumns (columnSum e K) K 1,
      nextColumns (columnSum e K) K 2,nextColumns (columnSum e K) K 3,
      nextColumns (columnSum e K) K 4,nextColumns (columnSum e K) K 5]=_
    rw [columns 0 (by omega),columns 1 (by omega),columns 2 (by omega),
      columns 3 (by omega),columns 4 (by omega),columns 5 (by omega)]
    exact word
  have four := congrArg (fun xs : List Nat => xs.take 4) image
  change wordPrefix (nextColumns (columnSum e K) K) 4=[10,4,6,4+9*c] at four
  have head := (sharedBand[ten_head_growing_four_frame]
    4 6 (4+9*c) (columnSum e K) K ad (by omega) mode four).1
  have tail := actual_overflowTail (columnSum e K) K 1 5 ad (by decide) (by omega) mode
  rw [Nat.sub_self,show K-1+1=K by omega,mode] at tail
  change OverflowTail (segment (nextColumns (columnSum e K) K) 1 5)
    (segment (columnSum e K) 1 5) (columnSum e K 0)
    (SevenColumn.carry (columnSum e K 0) 0) 1 at tail
  have rest := congrArg List.tail image
  change segment (nextColumns (columnSum e K) K) 1 5=[4,6,4+9*c,5+9*u,V] at rest
  rw [rest,head] at tail
  obtain ⟨cZero,uZero,lower,upper,a,b,r,T,ha,hb,hr,hT,sourceTail⟩ :=
    growing_bzero_sixth_profile c u V hc hu _ tail
  have sourceWord : wordPrefix (columnSum e K) 6=
      [9,14,1+9*a,3+9*b,2+9*r,T] := by
    change columnSum e K 0 :: segment (columnSum e K) 1 5=_
    rw [head,sourceTail]
  have physical := bzero_source_ports (columnSum e K) K a b r T ad
    sourceRoom ha hb hr mode sourceWord
  let n := DecimalDigits.carry (columnSum e K) (K-5)
  let m := DecimalDigits.carry (columnSum e K) (K-6)
  have hn : n<2 := by
    have h := DecimalDigits.carry_bounded (columnSum e K) K ad.2.2.1 (K-5) (by omega)
    omega
  have hm : m<2 := by
    have h := DecimalDigits.carry_bounded (columnSum e K) K ad.2.2.1 (K-6) (by omega)
    omega
  have fullHigh : wordPrefix (fun i => DecimalDigits.carry (columnSum e K) (K-i)) 7=
      [1,1,a,b,r,n,m] := by
    change wordPrefix (fun i => DecimalDigits.carry (columnSum e K) (K-i)) 5 ++
      [DecimalDigits.carry (columnSum e K) (K-5),
        DecimalDigits.carry (columnSum e K) (K-6)]=_
    rw [physical.2] <;> rfl
  have fifth := congrArg (fun xs : List Nat => xs.getD 4 0) sourceWord
  have sixth := congrArg (fun xs : List Nat => xs.getD 5 0) sourceWord
  have low5 := congrArg (fun xs : List Nat => xs.getD 5 0) physical.1
  change columnSum e K 4=2+9*r at fifth
  change columnSum e K 5=T at sixth
  change DecimalDigits.carry (columnSum e K) 5=r at low5
  have reverse := (folded_carry_transition (columnSum e K) K 5 (by omega) ad.2.2.2.1).2
  rw [show K-1-5=K-6 by omega,sixth] at reverse
  have scalarReverse : (T+m)/10=n := reverse.symm
  have delayed := folded_delay_update (columnSum e K) K 4 (by omega) ad.2.2.2.1
  rw [show K-1-4=K-5 by omega,fifth] at delayed
  have emission := folded_emission_overflow (columnSum e K) K 5 (by omega) mode
  have currentSixth := congrArg (fun xs : List Nat => xs.getD 5 0) image
  change nextColumns (columnSum e K) K 5=V at currentSixth
  rw [currentSixth,sixth,low5,delayed] at emission
  refine ⟨cZero,uZero,lower,upper,e,K,a,b,r,T,n,m,ce,sourceRoom,sameWidth,
    width,columns,mode,ha,hb,hr,hT,hn,hm,sourceWord,physical.1,fullHigh,rfl,rfl,
    scalarReverse,?_⟩
  exact emission

def SharedBZeroHistory (t W B : Nat) (d : Nat → Nat) : Prop :=
  GrowingSixthHistory t W B d ∧
    ∃ e K a b c u v n, 9≤K ∧ K+1=W ∧
      Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K=W ∧
      (∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      SixthPorts (columnSum e K) K B a b c u v n ∧ a=0 ∧
      (b=0 → c=0 ∧ u=0 ∧ 1≤B+9*v ∧ B+9*v≤12 ∧
        (4≤B → v=0) ∧ BZeroIncoming (t-1) K (B+9*v) e)

theorem refine_supplied_bzero_history
    (t W B : Nat) (d : Nat → Nat) (history : GrowingSixthHistory t W B d) :
    SharedBZeroHistory t W B d := by
  have originalHistory := history
  obtain ⟨_can,_room,_lower,_upper,_word,_positive,_currentRoom,
    e,K,a,b,c,u,v,n,wide,sameWidth,ce,width,columns,mode,ports⟩ := history
  have ha : a<2 := ports.1.1
  have hb : b<2 := ports.1.2.1
  have hc : c<2 := ports.1.2.2.1
  have hu : u<2 := ports.1.2.2.2.1
  have wordSix := ports.2.2.2.1
  have aZero : a=0 := by
    by_cases zero : a=0
    · exact zero
    · have one : a=1 := by omega
      have four := congrArg (fun xs : List Nat => xs.take 4) wordSix
      change wordPrefix (columnSum e K) 4=[10,4+9*a,6+9*b,4+9*c] at four
      rw [one] at four
      have impossible := sharedOld[actual_high_second_impossible]
        (t-1) K b c e (by omega) hb hc ce four
      exact False.elim impossible
  refine ⟨originalHistory,e,K,a,b,c,u,v,n,wide,sameWidth,ce,width,columns,mode,ports,
    aZero,?_⟩
  intro bZero
  have sourceWord : wordPrefix (columnSum e K) 6=
      [10,4,6,4+9*c,5+9*u,B+9*v] := by
    simpa only [aZero,bZero,Nat.mul_zero,Nat.add_zero] using wordSix
  obtain ⟨cZero,uZero,lower,upper,incoming⟩ :=
    actual_ten_four_six_positive_fifth_growing
      (t-1) K c u (B+9*v) e (by omega) hc hu ce sourceWord
  exact ⟨cZero,uZero,lower,upper,by intro hB; omega,incoming⟩

theorem actual_one_five_ten_ten_nine_bzero_history
    (t W B : Nat) (d : Nat → Nat) (room : 6≤W)
    (lower : 1≤B) (upper : B≤8)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[1,5,10,10,9,5+B]) :
    SharedBZeroHistory t W B d := by
  exact refine_supplied_bzero_history t W B d
    (actual_one_five_ten_ten_nine_growing_history t W B d room lower upper can word)

theorem shared_bzero_history_forget
    (t W B : Nat) (d : Nat → Nat) (history : SharedBZeroHistory t W B d) :
    GrowingSixthHistory t W B d := by
  exact history.1

#print axioms actual_ten_four_six_positive_fifth_growing
#print axioms refine_supplied_bzero_history
#print axioms actual_one_five_ten_ten_nine_bzero_history
#print axioms shared_bzero_history_forget
end P196.Actual196NongrowthAdjacency.OneFiveTenTenNineBZeroRestriction
