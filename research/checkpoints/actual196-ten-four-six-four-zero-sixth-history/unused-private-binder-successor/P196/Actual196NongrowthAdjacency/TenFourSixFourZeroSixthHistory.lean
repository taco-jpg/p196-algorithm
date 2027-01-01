import Lean.PrivateName
import P196.Actual196NongrowthAdjacency.OneFiveTenTenNineBZeroRestriction
import P196.Actual196NongrowthAdjacency.NineFourteenOneTwelveExclusion

/-! SOURCE_ONLY_UNCOMPILED.
The remaining actual [10,4,6,4,4+9*u,0] family has a complete SAME
growing predecessor. Existing first-four inverse contracts and the
small-fifth actual obstruction are reused without reconstruction. -/
namespace P196.Actual196NongrowthAdjacency.TenFourSixFourZeroSixthHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneLowFourStepMode
set_option autoImplicit false
set_option Elab.async false

macro "zeroShared[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.OneFiveTenTenNineBZeroRestriction
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (supplier ++ n.getId))).raw⟩
macro "zeroBand[" n:ident "]" : term => do
  let supplier := `P196.Actual196BandP1EscapeRestriction
  let ns := `Actual196BandP1EscapeRestriction
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (ns ++ n.getId))).raw⟩
macro "zeroTerminal[" n:ident "]" : term => do
  let supplier := `P196.Actual196BandP1TerminalHistories
  let ns := `Actual196BandP1TerminalHistories
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (ns ++ n.getId))).raw⟩
macro "zeroCap[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.OneFiveElevenThirteenFiveExclusion
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (supplier ++ n.getId))).raw⟩

private theorem first_five_source
    (u : Nat) (hu : u<2) (s : List Nat)
    (no : NoOverflow [10,4,6,4,4+9*u] s 0 0) :
    s=[5,2,3,2,2+4*u] := by
  obtain ⟨r,whole,tail⟩ := zeroShared[bzero_four_view] 0 (by decide) [4+9*u] s no
  have last := zeroShared[last_unique_word] (4+9*u) 0 0 r
    (by omega) (by omega) (by omega) (by decide) tail
  have value : 10*0+(4+9*u-0)/2=2+4*u := by omega
  rw [whole,last,value] <;> rfl

private theorem middle_five_source
    (u : Nat) (hu : u<2) (s : List Nat)
    (no : NoOverflow [5,2,3,2,2+4*u] s 0 0) :
    s=[2,11,1,1,1+2*u] := by
  obtain ⟨r,whole,tail⟩ :=
    zeroShared[bzero_middle_four_view] 0 (by decide) [2+4*u] s no
  have last := zeroShared[last_unique_word] (2+4*u) 0 0 r
    (by omega) (by omega) (by omega) (by decide) tail
  have value : 10*0+(2+4*u-0)/2=1+2*u := by omega
  rw [whole,last,value] <;> rfl

private theorem last_five_source
    (u : Nat) (hu : u<2) (s : List Nat)
    (no : NoOverflow [2,11,1,1,1+2*u] s 0 0) :
    s=[1,5,10,10,u] := by
  obtain ⟨r,whole,tail⟩ :=
    zeroShared[bzero_last_four_view] 0 (by decide) [1+2*u] s no
  have last := zeroShared[last_unique_word] (1+2*u) 1 0 r
    (by omega) (by omega) (by omega) (by decide) tail
  have value : 10*0+(1+2*u-1)/2=u := by omega
  rw [whole,last,value] <;> rfl

private theorem actual_nongrowing_impossible
    (t W u K : Nat) (d e : Nat → Nat)
    (room : 6≤W) (hu : u<2)
    (ce : Canonical (orbit 196 (t-1)) e K) (sameK : K=W)
    (columns : ∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i)
    (mode : DecimalDigits.carry (columnSum e K) K=0)
    (word : wordPrefix (columnSum d W) 5=[10,4,6,4,4+9*u]) : False := by
  have image := (zeroCap[image_five] (columnSum e K) K W d (by omega) columns).trans word
  have noE := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
    (columnSum e K) K 5 [10,4,6,4,4+9*u]
    (canonical_admissible _ _ _ ce) (by omega) mode image
  have sourceE := first_five_source u hu _ noE
  have fourE := congrArg (fun xs : List Nat => xs.take 4) sourceE
  change wordPrefix (columnSum e K) 4=[5,2,3,2] at fourE
  obtain ⟨f,J,cf,sameJ,_widthF,columnsF,modeF,_noFourF⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.actual_nongrowing_four_relation
      (t-1) K 5 2 3 2 e (by omega) ce fourE
      (zeroTerminal[five_two_forward_nongrowing] 3 2)
  have imageF := (zeroCap[image_five] (columnSum f J) J K e (by omega) columnsF).trans sourceE
  have noF := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
    (columnSum f J) J 5 [5,2,3,2,2+4*u]
    (canonical_admissible _ _ _ cf) (by omega) modeF imageF
  have sourceF := middle_five_source u hu _ noF
  have fourF := congrArg (fun xs : List Nat => xs.take 4) sourceF
  change wordPrefix (columnSum f J) 4=[2,11,1,1] at fourF
  obtain ⟨g,N,cg,sameN,_widthG,columnsG,modeG,_noFourG⟩ :=
    Actual196BandP1TerminalHistories.actual_two_eleven_four_nongrowing_predecessor
      ((t-1)-1) J 1 1 f (by omega) cf fourF
  have imageG := (zeroCap[image_five] (columnSum g N) N J f (by omega) columnsG).trans sourceF
  have noG := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
    (columnSum g N) N 5 [2,11,1,1,1+2*u]
    (canonical_admissible _ _ _ cg) (by omega) modeG imageG
  have sourceG := last_five_source u hu _ noG
  exact zeroShared[actual_one_five_ten_ten_small_impossible]
    (((t-1)-1)-1) N u g (by omega) (by omega) cg sourceG

private theorem original_scalar_zero_witness :
    1<2 ∧ 0<2 ∧ 9<19 ∧ 0<19 ∧ 1<2 ∧ 1<2 ∧
    SevenColumn.carry 9 1=1 ∧
    4+9*1=SevenColumn.lowDigit 9 0+SevenColumn.lowDigit (3+9*0) 1 ∧
    0=SevenColumn.lowDigit 0 (SevenColumn.carry 9 0)+SevenColumn.lowDigit 9 1 ∧
    0≠9+1 := by
  decide

private theorem terminal_zero_scalar
    (u b E T r n : Nat)
    (hu : u<2) (hb : b<2) (hE : E<19) (_hT : T<19)
    (_hr : r<2) (hn : n<2)
    (reverse : SevenColumn.carry E n=r)
    (fifth : 4+9*u=SevenColumn.lowDigit E b+SevenColumn.lowDigit (3+9*b) r)
    (sixth : 0=SevenColumn.lowDigit T (SevenColumn.carry E b)+SevenColumn.lowDigit E n) :
    E=10-u ∧ r=1 ∧ n=u ∧ (u=1 → b=0) := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at reverse fifth sixth
  have residue : (E+n)%10=0 := by omega
  have total : E+n=10 := by
    have alternatives : E+n=0 ∨ E+n=10 := by omega
    rcases alternatives with zero | ten
    · have eZero : E=0 := by omega
      have rZero : r=0 := by omega
      rcases (show b=0 ∨ b=1 by omega) with bZero | bOne
      · rw [eZero,rZero,bZero] at fifth
        omega
      · rw [eZero,rZero,bOne] at fifth
        omega
    · exact ten
  have rOne : r=1 := by omega
  rcases (show u=0 ∨ u=1 by omega) with rfl | rfl <;>
    rcases (show b=0 ∨ b=1 by omega) with rfl | rfl <;>
    omega

private theorem growing_source_profile
    (u : Nat) (hu : u<2) (s : List Nat)
    (tail : OverflowTail [4,6,4,4+9*u,0] s 9 0 1) :
    ∃ a b T, a<2 ∧ b<2 ∧ T<19 ∧ (u=1 → b=0) ∧
      s=[14,1+9*a,3+9*b,10-u,T] := by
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
  obtain ⟨aFourteen,zOne⟩ :=
    zeroShared[ten_four_second_scalar] A z a hA hz ha outer reverseA second
  have lowA : SevenColumn.carry A 0=1 := by rw [aFourteen] <;> decide
  rw [aFourteen,zOne] at reverseA
  rw [lowA,aFourteen] at third
  have first := growing_source_balance 5 1 1 C a b
    (by decide) (by decide) (by decide) hC ha hb reverseA third reverseC
  rw [first.1] at reverseC
  rw [lowA,first.2,first.1] at fourth
  have next := growing_source_balance 1 3 a D b r
    (by decide) (by decide) ha hD hb hr reverseC fourth reverseD
  rw [lowA,first.2,next.2,next.1] at fifth
  rw [lowA,first.2,next.2] at sixth
  obtain ⟨eValue,_rOne,_nValue,restriction⟩ :=
    terminal_zero_scalar u b E T r n hu hb hE hT hr hn reverseE fifth sixth
  refine ⟨a,b,T,ha,hb,hT,restriction,?_⟩
  cases tail5
  rw [list1,list2,list3,list4,list5,aFourteen,first.1,next.1,eValue] <;> rfl

private theorem physical_source_ports
    (q : Nat → Nat) (K u a b T : Nat)
    (ad : Admissible K q) (room : 6≤K)
    (hu : u<2) (ha : a<2) (hb : b<2) (hT : T<19) (restriction : u=1 → b=0)
    (mode : DecimalDigits.carry q K=1)
    (word : wordPrefix q 6=[9,14,1+9*a,3+9*b,10-u,T])
    (output : nextColumns q K 5=0) :
    T=9+u ∧ ∃ n, n<2 ∧
      wordPrefix (DecimalDigits.carry q) 7=[0,0,1,a,b,1-u,1] ∧
      wordPrefix (fun i => DecimalDigits.carry q (K-i)) 7=[1,1,a,b,1,u,n] ∧
      (u=0 → n=0) := by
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
  change q 4=10-u at fifth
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
  have low5 : DecimalDigits.carry q 5=1-u := by
    change (q 4+DecimalDigits.carry q 4)/10=1-u
    rw [fifth,low4]
    rcases (show u=0 ∨ u=1 by omega) with rfl | rfl
    · omega
    · have bZero := restriction rfl
      rw [bZero] <;> decide
  have bound1 := DecimalDigits.carry_bounded q K ad.2.2.1 (K-1) (by omega)
  have bound3 := DecimalDigits.carry_bounded q K ad.2.2.1 (K-3) (by omega)
  have bound4 := DecimalDigits.carry_bounded q K ad.2.2.1 (K-4) (by omega)
  have bound5 := DecimalDigits.carry_bounded q K ad.2.2.1 (K-5) (by omega)
  have reverse0 := (folded_carry_transition q K 0 (by omega) ad.2.2.2.1).2
  have reverse2 := (folded_carry_transition q K 2 (by omega) ad.2.2.2.1).2
  have reverse3 := (folded_carry_transition q K 3 (by omega) ad.2.2.2.1).2
  have reverse4 := (folded_carry_transition q K 4 (by omega) ad.2.2.2.1).2
  have reverse5 := (folded_carry_transition q K 5 (by omega) ad.2.2.2.1).2
  simp only [Nat.sub_zero,mode,first] at reverse0
  rw [show K-1-2=K-3 by omega,third] at reverse2
  rw [show K-1-3=K-4 by omega,fourth] at reverse3
  rw [show K-1-4=K-5 by omega,fifth] at reverse4
  rw [show K-1-5=K-6 by omega,sixth] at reverse5
  have high1 : DecimalDigits.carry q (K-1)=1 := by omega
  have high2 : DecimalDigits.carry q (K-2)=a := by omega
  have high3 : DecimalDigits.carry q (K-3)=b := by omega
  have delayed := folded_delay_update q K 4 (by omega) ad.2.2.2.1
  rw [show K-1-4=K-5 by omega,fifth] at delayed
  have emission := folded_emission_overflow q K 5 (by omega) mode
  rw [output,sixth,low5,delayed] at emission
  have high5 : DecimalDigits.carry q (K-5)=u := by omega
  have high4 : DecimalDigits.carry q (K-4)=1 := by omega
  let n := DecimalDigits.carry q (K-6)
  have hn : n<2 := by
    have bound := DecimalDigits.carry_bounded q K ad.2.2.1 (K-6) (by omega)
    omega
  change DecimalDigits.carry q (K-5)=(T+n)/10 at reverse5
  rw [high5] at reverse5
  have tValue : T=9+u := by omega
  have low6 : DecimalDigits.carry q 6=1 := by
    change (q 5+DecimalDigits.carry q 5)/10=1
    rw [sixth,low5,tValue]
    omega
  have zero : u=0 → n=0 := by
    intro h
    omega
  refine ⟨tValue,n,hn,?_,?_,zero⟩
  · change [0,DecimalDigits.carry q 1,DecimalDigits.carry q 2,
      DecimalDigits.carry q 3,DecimalDigits.carry q 4,DecimalDigits.carry q 5,
      DecimalDigits.carry q 6]=_
    rw [low1,low2,low3,low4,low5,low6]
  · change [DecimalDigits.carry q K,DecimalDigits.carry q (K-1),
      DecimalDigits.carry q (K-2),DecimalDigits.carry q (K-3),
      DecimalDigits.carry q (K-4),DecimalDigits.carry q (K-5),n]=_
    rw [mode,high1,high2,high3,high4,high5]

def ZeroSixthGrowingHistory (t W u : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d W ∧ 6≤W ∧ u<2 ∧
    wordPrefix (columnSum d W) 6=[10,4,6,4,4+9*u,0] ∧ 0<t ∧
    ∃ e K b n, Canonical (orbit 196 (t-1)) e K ∧ 6≤K ∧ K+1=W ∧
      nextWidth (columnSum e K) K=W ∧
      (∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧ b<2 ∧ n<2 ∧
      (u=1 → b=0) ∧
      wordPrefix (columnSum e K) 6=[9,14,10,3+9*b,10-u,9+u] ∧
      wordPrefix (DecimalDigits.carry (columnSum e K)) 7=[0,0,1,1,b,1-u,1] ∧
      wordPrefix (fun i => DecimalDigits.carry (columnSum e K) (K-i)) 7=
        [1,1,1,b,1,u,n] ∧
      (u=0 → n=0)

theorem actual_ten_four_six_four_zero_sixth_growing_history
    (t W u : Nat) (d : Nat → Nat) (room : 6≤W) (hu : u<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[10,4,6,4,4+9*u,0]) :
    ZeroSixthGrowingHistory t W u d := by
  have currentRoom : 7≤W := by
    by_cases six : W=6
    · have ad := canonical_admissible _ _ _ can
      have third := congrArg (fun xs : List Nat => xs.getD 2 0) word
      have fourth := congrArg (fun xs : List Nat => xs.getD 3 0) word
      change columnSum d W 2=6 at third
      change columnSum d W 3=4 at fourth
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
      change wordPrefix (columnSum d W) 5=[10,4,6,4,4+9*u] at five
      exact False.elim (actual_nongrowing_impossible
        t W u K d e room hu ce sameK columns zero five)
    · have bit := DecimalDigits.carry_bounded (columnSum e K) K ad.2.2.1 K (Nat.le_refl K)
      omega
  have sameWidth : K+1=W := by simpa [nextWidth,mode] using width
  have image : wordPrefix (nextColumns (columnSum e K) K) 6=
      [10,4,6,4,4+9*u,0] := by
    change [nextColumns (columnSum e K) K 0,nextColumns (columnSum e K) K 1,
      nextColumns (columnSum e K) K 2,nextColumns (columnSum e K) K 3,
      nextColumns (columnSum e K) K 4,nextColumns (columnSum e K) K 5]=_
    rw [columns 0 (by omega),columns 1 (by omega),columns 2 (by omega),
      columns 3 (by omega),columns 4 (by omega),columns 5 (by omega)]
    exact word
  have four := congrArg (fun xs : List Nat => xs.take 4) image
  change wordPrefix (nextColumns (columnSum e K) K) 4=[10,4,6,4] at four
  have head := (zeroBand[ten_head_growing_four_frame]
    4 6 4 (columnSum e K) K ad (by omega) mode four).1
  have tail := actual_overflowTail (columnSum e K) K 1 5 ad (by decide) (by omega) mode
  rw [Nat.sub_self,show K-1+1=K by omega,mode] at tail
  change OverflowTail (segment (nextColumns (columnSum e K) K) 1 5)
    (segment (columnSum e K) 1 5) (columnSum e K 0)
    (SevenColumn.carry (columnSum e K 0) 0) 1 at tail
  have rest := congrArg List.tail image
  change segment (nextColumns (columnSum e K) K) 1 5=[4,6,4,4+9*u,0] at rest
  rw [rest,head] at tail
  obtain ⟨a,b,T,ha,hb,hT,restriction,sourceTail⟩ := growing_source_profile u hu _ tail
  have sourceWord : wordPrefix (columnSum e K) 6=
      [9,14,1+9*a,3+9*b,10-u,T] := by
    change columnSum e K 0 :: segment (columnSum e K) 1 5=_
    rw [head,sourceTail]
  have firstFour := congrArg (fun xs : List Nat => xs.take 4) sourceWord
  change wordPrefix (columnSum e K) 4=[9,14,1+9*a,3+9*b] at firstFour
  have aOne :=
    P196.Actual196NongrowthAdjacency.NineFourteenOneTwelveExclusion.actual_nine_fourteen_selected_fourth_high_third
      (t-1) K a b e ha hb ce firstFour
  subst a
  have output := congrArg (fun xs : List Nat => xs.getD 5 0) image
  change nextColumns (columnSum e K) K 5=0 at output
  obtain ⟨tValue,n,hn,low,high,zero⟩ := physical_source_ports
    (columnSum e K) K u 1 b T ad sourceRoom hu (by decide) hb hT restriction mode sourceWord output
  rw [tValue] at sourceWord
  exact ⟨can,room,hu,word,positive,e,K,b,n,ce,sourceRoom,sameWidth,width,columns,
    mode,hb,hn,restriction,sourceWord,low,high,zero⟩

#print axioms actual_ten_four_six_four_zero_sixth_growing_history
end P196.Actual196NongrowthAdjacency.TenFourSixFourZeroSixthHistory
