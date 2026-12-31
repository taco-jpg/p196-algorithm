import P196.Actual196TwoFourteenPZeroWidthBoundary

/-! A supplied actual [1,10,18,U] history is refined on its original two predecessors.
The CP152/153 selections and their proofs are imported unchanged. -/
namespace P196.Actual196NongrowthAdjacency.OneTenEighteenIncoming

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196TwoFourteenPZeroPrehistory Actual196TwoFourteenPZeroAZero
open Actual196TwoFourteenPZeroAZeroGrowing
open Actual196TwoFourteenPZeroEndpointNext
open Actual196TwoFourteenPZeroWidthBoundary

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def SelectedFourth (U : Nat) : Prop :=
  U=11 ∨ U=12 ∨ U=13 ∨ U=17 ∨ U=18

def IncomingFourthCases (U a y v : Nat) : Prop :=
  (U=11 ∧ a=0 ∧ y=1 ∧ v=0) ∨
  (U=11 ∧ a=1 ∧ y=5 ∧ v=1) ∨
  (U=12 ∧ a=0 ∧ y=1 ∧ v=1) ∨
  (U=12 ∧ a=1 ∧ y=6 ∧ v=0) ∨
  (U=13 ∧ a=0 ∧ y=2 ∧ v=0) ∨
  (U=13 ∧ a=1 ∧ y=6 ∧ v=1) ∨
  (U=17 ∧ a=0 ∧ y=4 ∧ v=0) ∨
  (U=17 ∧ a=1 ∧ y=8 ∧ v=1) ∨
  (U=18 ∧ a=1 ∧ y=9 ∧ v=0)

/- Resource isolation: this arithmetic lemma has only ordinary Nat
parameters. The original physical proof supplies its exact SAME-row equation. -/
private theorem growing_fourth_scalar
    (x n U : Nat) (hx : x≤18) (hn : n≤1) (hU : 11≤U)
    (emission : U=(x+1)%10+(18+(x+n)/10)%10) :
    (x+1)/10=(x+n)/10 ∧ x+9=U+9*((x+1)/10) := by
  revert emission
  by_cases small : x≤8
  · have low : (x+1)/10=0 := by omega
    have high : (x+n)/10=0 := by omega
    have digit : (x+1)%10=x+1 := by omega
    intro emission
    rw [high,digit] at emission
    change U=x+1+8 at emission
    refine ⟨by rw [low,high],?_⟩
    rw [low]
    omega
  · by_cases nine : x=9
    · subst x
      intro emission
      have bound : (18+(9+n)/10)%10<10 := Nat.mod_lt _ (by decide)
      change U=0+(18+(9+n)/10)%10 at emission
      omega
    · have large : 10≤x := by omega
      have low : (x+1)/10=1 := by omega
      have high : (x+n)/10=1 := by omega
      have digit : (x+1)%10+10=x+1 := by omega
      intro emission
      rw [high] at emission
      change U=(x+1)%10+9 at emission
      refine ⟨by rw [low,high],?_⟩
      rw [low]
      omega

#check growing_fourth_scalar

private theorem eighteen_add_bit_division
    (n : Nat) (hn : n≤1) : (18+n)/10=1 := by omega

#check eighteen_add_bit_division

private theorem growing_fourth_physical
    (q : Nat → Nat) (K U x : Nat) (ad : Admissible K q)
    (hK : 4≤K) (ho : DecimalDigits.carry q K=1)
    (word : wordPrefix q 4=[10,18,18,x])
    (image : nextColumns q K 3=U) (hU : 11≤U) :
    ∃ a n, a<2 ∧ n<2 ∧ x+9=U+9*a ∧
      DecimalDigits.carry q 1=1 ∧ DecimalDigits.carry q 2=1 ∧
      DecimalDigits.carry q 3=1 ∧ DecimalDigits.carry q 4=a ∧
      DecimalDigits.carry q (K-1)=1 ∧
      DecimalDigits.carry q (K-2)=1 ∧
      DecimalDigits.carry q (K-3)=a ∧
      DecimalDigits.carry q (K-4)=n := by
  have index1 : 1<K := Nat.lt_of_lt_of_le (by decide : 1<4) hK
  have index2 : 2<K := Nat.lt_of_lt_of_le (by decide : 2<4) hK
  have index3 : 3<K := Nat.lt_of_lt_of_le (by decide : 3<4) hK
  have sub2 : K-1-1=K-2 := Nat.sub_sub K 1 1
  have sub3 : K-1-2=K-3 := Nat.sub_sub K 1 2
  have sub4 : K-1-3=K-4 := Nat.sub_sub K 1 3
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) word
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) word
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) word
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) word
  change q 0=10 at h0
  change q 1=18 at h1
  change q 2=18 at h2
  change q 3=x at h3
  have low1 : DecimalDigits.carry q 1=1 := by
    change (q 0+0)/10=1
    rw [h0]
  have low2 : DecimalDigits.carry q 2=1 := by
    change (q 1+DecimalDigits.carry q 1)/10=1
    rw [h1,low1]
  have low3 : DecimalDigits.carry q 3=1 := by
    change (q 2+DecimalDigits.carry q 2)/10=1
    rw [h2,low2]
  have low4 : DecimalDigits.carry q 4=(x+1)/10 := by
    change (q 3+DecimalDigits.carry q 3)/10=(x+1)/10
    rw [h3,low3]
  have nx := ad.2.2.1 3 index3
  rw [h3] at nx
  have nb := DecimalDigits.carry_bounded q K ad.2.2.1 (K-4) (Nat.sub_le K 4)
  have ab := DecimalDigits.carry_bounded q K ad.2.2.1 4 hK
  have cut3 := (folded_carry_transition q K 3 index3 ad.2.2.2.1).2
  rw [sub4,h3] at cut3
  have delay := folded_delay_update q K 2 index2 ad.2.2.2.1
  rw [sub3,h2] at delay
  have emission := folded_emission_overflow q K 3 index3 ho
  rw [image,h3,low3,delay,cut3] at emission
  have scalar :=
    growing_fourth_scalar x (DecimalDigits.carry q (K-4)) U nx nb hU emission
  have high2 := (folded_carry_transition q K 2 index2 ad.2.2.2.1).2
  rw [sub3,h2] at high2
  have cut3Bound := DecimalDigits.carry_bounded q K ad.2.2.1 (K-3) (Nat.sub_le K 3)
  have high2one : DecimalDigits.carry q (K-2)=1 :=
    high2.trans (eighteen_add_bit_division (DecimalDigits.carry q (K-3)) cut3Bound)
  have high1 := (folded_carry_transition q K 1 index1 ad.2.2.2.1).2
  rw [sub2,h1,high2one] at high1
  have high1one : DecimalDigits.carry q (K-1)=1 := high1
  refine ⟨DecimalDigits.carry q 4,DecimalDigits.carry q (K-4),
    Nat.lt_succ_of_le ab,Nat.lt_succ_of_le nb,?_,
    low1,low2,low3,rfl,high1one,high2one,?_,rfl⟩
  · rw [low4]
    exact scalar.2
  · rw [low4,cut3]
    exact scalar.1.symm

#check growing_fourth_physical

private theorem nongrowing_fourth_physical
    (q : Nat → Nat) (K x y v : Nat) (ad : Admissible K q)
    (hK : 4≤K) (ho : DecimalDigits.carry q K=0)
    (word : wordPrefix q 4=[5,9,9,y])
    (image0 : nextColumns q K 0=10)
    (image3 : nextColumns q K 3=x)
    (hv : v<2) (linear : x=2*y+v) :
    y<10 ∧ DecimalDigits.carry q 1=0 ∧
      DecimalDigits.carry q 2=0 ∧ DecimalDigits.carry q 3=0 ∧
      DecimalDigits.carry q 4=0 ∧
      DecimalDigits.carry q (K-1)=0 ∧
      DecimalDigits.carry q (K-2)=0 ∧
      DecimalDigits.carry q (K-3)=0 ∧
      DecimalDigits.carry q (K-4)=v := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) word
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) word
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) word
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) word
  change q 0=5 at h0
  change q 1=9 at h1
  change q 2=9 at h2
  change q 3=y at h3
  have low1 : DecimalDigits.carry q 1=0 := by
    simp [DecimalDigits.carry,h0]
  have low2 : DecimalDigits.carry q 2=0 := by
    change (q 1+DecimalDigits.carry q 1)/10=0
    rw [h1,low1]
  have low3 : DecimalDigits.carry q 3=0 := by
    change (q 2+DecimalDigits.carry q 2)/10=0
    rw [h2,low2]
  have upper1Bound := DecimalDigits.carry_bounded q K ad.2.2.1 (K-1) (by omega)
  have emit0 := folded_emission_no_overflow q K 0 (by omega) ad.2.2.2.1 ho
  rw [image0,h0] at emit0
  change 10=5+(5+DecimalDigits.carry q (K-1))%10 at emit0
  have high1 : DecimalDigits.carry q (K-1)=0 := by omega
  have high2 := (folded_carry_transition q K 1 (by omega) ad.2.2.2.1).2
  rw [show K-1-1=K-2 from by omega,h1,high1] at high2
  have high2zero : DecimalDigits.carry q (K-2)=0 := by omega
  have high3 := (folded_carry_transition q K 2 (by omega) ad.2.2.2.1).2
  rw [show K-1-2=K-3 from by omega,h2,high2zero] at high3
  have high3zero : DecimalDigits.carry q (K-3)=0 := by omega
  have high4 := (folded_carry_transition q K 3 (by omega) ad.2.2.2.1).2
  rw [show K-1-3=K-4 from by omega,h3,high3zero] at high4
  have small : y+DecimalDigits.carry q (K-4)<10 := by omega
  have low4 : DecimalDigits.carry q 4=0 := by
    change (q 3+DecimalDigits.carry q 3)/10=0
    rw [h3,low3]
    omega
  have emit3 := folded_emission_no_overflow q K 3 (by omega) ad.2.2.2.1 ho
  rw [show K-1-3=K-4 from by omega,image3,h3,low3] at emit3
  have physical : DecimalDigits.carry q (K-4)=v := by omega
  exact ⟨by omega,low1,low2,low3,low4,high1,high2zero,high3zero,physical⟩

#check nongrowing_fourth_physical

def IncomingHistory (t W U : Nat) (d : Nat → Nat) : Prop :=
  ∃ (e : Nat → Nat) (K x a n : Nat) (f : Nat → Nat) (J y v : Nat),
    Canonical (orbit 196 (t-1)) e K ∧ K+1=W ∧ 6≤K ∧
    nextWidth (columnSum e K) K=W ∧
    (∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧
    wordPrefix (columnSum e K) 4=[10,18,18,x] ∧
    OverflowTail [10,18,U] (segment (columnSum e K) 1 3) 10 1 1 ∧
    AZeroTenPrevious (t-1) K 1 1 x e ∧
    SameNongrowingFourStep (t-1) K e f J [10,18,18,x] [5,9,9,y] ∧
    2≤t ∧ J=K ∧ a<2 ∧ n<2 ∧ y<10 ∧ v<2 ∧
    x+9=U+9*a ∧ x=2*y+v ∧ IncomingFourthCases U a y v ∧
    DecimalDigits.carry (columnSum e K) 1=1 ∧
    DecimalDigits.carry (columnSum e K) 2=1 ∧
    DecimalDigits.carry (columnSum e K) 3=1 ∧
    DecimalDigits.carry (columnSum e K) 4=a ∧
    DecimalDigits.carry (columnSum e K) (K-1)=1 ∧
    DecimalDigits.carry (columnSum e K) (K-2)=1 ∧
    DecimalDigits.carry (columnSum e K) (K-3)=a ∧
    DecimalDigits.carry (columnSum e K) (K-4)=n ∧
    DecimalDigits.carry (columnSum f J) 1=0 ∧
    DecimalDigits.carry (columnSum f J) 2=0 ∧
    DecimalDigits.carry (columnSum f J) 3=0 ∧
    DecimalDigits.carry (columnSum f J) 4=0 ∧
    DecimalDigits.carry (columnSum f J) (J-1)=0 ∧
    DecimalDigits.carry (columnSum f J) (J-2)=0 ∧
    DecimalDigits.carry (columnSum f J) (J-3)=0 ∧
    DecimalDigits.carry (columnSum f J) (J-4)=v ∧
    columnSum d W 4+9+a=U+n+(columnSum e K 4+a)%10

/- Resource isolation after the passing nongrowing physical prefix.
Only ordinary Nat equations are supplied to these private arithmetic proofs. -/
private theorem refinement_selected_lower (U : Nat) (hU : SelectedFourth U) :
    11≤U := by
  rcases hU with h|h|h|h|h <;> omega

private theorem refinement_fifth_scalar
    (U x a n D E : Nat) (ha : a<2) (hn : n<2)
    (relation : x+9=U+9*a) (high : a=(x+n)/10)
    (emission : D=(E+a)%10+(x+n)%10) :
    (D+9+a=U+n+(E+a)%10) ∧ U≤D+10 ∧ D≤U+1 := by
  have digit : (E+a)%10<10 := Nat.mod_lt _ (by decide)
  omega

private theorem refinement_nongrowing_linear
    (x y v : Nat) (hy : y<19) (hv : v<2)
    (port : SevenColumn.carry y v=0)
    (emission : x=SevenColumn.lowDigit y 0+SevenColumn.lowDigit y v) :
    x=2*y+v := by
  simp only [SevenColumn.carry] at port
  simp only [SevenColumn.lowDigit,Nat.add_zero] at emission
  omega

private theorem refinement_fourth_choices
    (U a x y v : Nat) (hU : SelectedFourth U)
    (ha : a<2) (_hy : y<10) (hv : v<2)
    (relation : x+9=U+9*a) (linear : x=2*y+v)
    (low : a=(x+1)/10) : IncomingFourthCases U a y v := by
  unfold IncomingFourthCases
  have choiceA : a=0 ∨ a=1 := by omega
  rcases hU with rfl | rfl | rfl | rfl | rfl
  · rcases choiceA with rfl | rfl
    · exact Or.inl ⟨rfl,rfl,by omega,by omega⟩
    · exact Or.inr (Or.inl ⟨rfl,rfl,by omega,by omega⟩)
  · rcases choiceA with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl,by omega,by omega⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,by omega,by omega⟩)))
  · rcases choiceA with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,by omega,by omega⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,by omega,by omega⟩)))))
  · rcases choiceA with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,by omega,by omega⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,by omega,by omega⟩)))))))
  · rcases choiceA with rfl | rfl
    · have impossible : False := by omega
      exact False.elim impossible
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl,rfl,by omega,by omega⟩))))))))

private theorem refinement_width_five
    (K J : Nat) (hK : 5≤K) (same : J=K) (small : ¬6≤K) :
    J=5 := by omega

private theorem refinement_odd_center_impossible
    (digit : Nat) (center : digit+digit=9) : False := by omega

private theorem refinement_clock (t : Nat) (previous : 0<t-1) :
    2≤t := by omega

theorem refine_supplied_one_ten_eighteen_incoming
    (t W U : Nat) (d : Nat → Nat) (hU : SelectedFourth U)
    (word : wordPrefix (columnSum d W) 4=[1,10,18,U])
    (history : OneTenHighGrowingPrevious t W 1 U d) :
    (OneTenHighGrowingPrevious t W 1 U d ∧ IncomingHistory t W U d) ∧
      U≤columnSum d W 4+10 ∧ columnSum d W 4≤U+1 := by
  have keep := history
  obtain ⟨e,K,he,hKW,hK,hwidth,hmap,ho,u,x,hu,hu1,hsource,tail⟩ := history
  have uone : u=1 := Nat.le_antisymm (Nat.le_of_lt_succ hu) hu1
  subst u
  change wordPrefix (columnSum e K) 4=[10,18,18,x] at hsource
  have hK5 := actual_ten_eighteen_width_at_least_five (t-1) K 18 x e hK he hsource
  have ad := canonical_admissible _ _ _ he
  have hW5 : 5≤W := hKW ▸ Nat.succ_le_succ hK
  have index3K : 3<K := Nat.lt_of_lt_of_le (by decide : 3<4) hK
  have index4K : 4<K := Nat.lt_of_lt_of_le (by decide : 4<5) hK5
  have index3W : 3<W := Nat.lt_of_lt_of_le (by decide : 3<5) hW5
  have index4W : 4<W := Nat.lt_of_lt_of_le (by decide : 4<5) hW5
  have current3 := congrArg (fun s : List Nat => s.getD 3 0) word
  change columnSum d W 3=U at current3
  have emit3 : nextColumns (columnSum e K) K 3=U :=
    (hmap 3 index3W).trans current3
  obtain ⟨a,n,ha,hn,hrelation,elo1,elo2,elo3,elo4,ehi1,ehi2,ehi3,ehi4⟩ :=
    growing_fourth_physical (columnSum e K) K U x ad hK ho hsource emit3
      (refinement_selected_lower U hU)
  have third := congrArg (fun s : List Nat => s.getD 3 0) hsource
  change columnSum e K 3=x at third
  have delayed := folded_delay_update (columnSum e K) K 3 index3K ad.2.2.2.1
  rw [Nat.sub_sub K 1 3,third,ehi4] at delayed
  have emit4 := folded_emission_overflow (columnSum e K) K 4 index4K ho
  rw [hmap 4 index4W,elo4,delayed] at emit4
  have high4 := (folded_carry_transition (columnSum e K) K 3
    index3K ad.2.2.2.1).2
  rw [Nat.sub_sub K 1 3,third,ehi3,ehi4] at high4
  have low4 := (folded_carry_transition (columnSum e K) K 3
    index3K ad.2.2.2.1).1
  rw [third,elo3,elo4] at low4
  have fifth := refinement_fifth_scalar U x a n
    (columnSum d W 4) (columnSum e K 4) ha hn hrelation high4 emit4
  have fifthBalance := fifth.1
  have fifthBounds := fifth.2
  have previous := actual_ten_eighteen_azero_predecessor
    (t-1) K 1 1 x e hK5 (by decide) (by decide) (by decide) he hsource
  have keepPrevious := previous
  obtain ⟨f,J,y,v,step,hy,hv,port,emission⟩ := previous
  change SameNongrowingFourStep (t-1) K e f J [10,18,18,x] [5,9,9,y] at step
  have keepStep := step
  obtain ⟨hf,hJK,_hwidthf,hmapf,hof,_hcurrentf,hsourcef,_hno⟩ := step
  have linear : x=2*y+v :=
    refinement_nongrowing_linear x y v hy hv port emission
  have e0 := congrArg (fun s : List Nat => s.getD 0 0) hsource
  have e3 := congrArg (fun s : List Nat => s.getD 3 0) hsource
  change columnSum e K 0=10 at e0
  change columnSum e K 3=x at e3
  have fad := canonical_admissible _ _ _ hf
  have hJ4 : 4≤J := hJK.symm ▸ hK
  have index0K : 0<K := Nat.lt_of_lt_of_le (by decide : 0<4) hK
  obtain ⟨hy10,flo1,flo2,flo3,flo4,fhi1,fhi2,fhi3,fhi4⟩ :=
    nongrowing_fourth_physical (columnSum f J) J x y v fad hJ4 hof hsourcef
      ((hmapf 0 index0K).trans e0) ((hmapf 3 index3K).trans e3) hv linear
  have hK6 : 6≤K := by
    by_cases good : 6≤K
    · exact good
    · have Jfive : J=5 := refinement_width_five K J hK5 hJK good
      have center := congrArg (fun s : List Nat => s.getD 2 0) hsourcef
      change columnSum f J 2=9 at center
      rw [Jfive] at center
      change f 2+f 2=9 at center
      exact False.elim (refinement_odd_center_impossible (f 2) center)
  have time := actual_width_four_positive (t-1) K e hK he
  have choices : IncomingFourthCases U a y v :=
    refinement_fourth_choices U a x y v hU ha hy10 hv hrelation linear low4
  have refined : OneTenHighGrowingPrevious t W 1 U d ∧ IncomingHistory t W U d :=
    ⟨keep,e,K,x,a,n,f,J,y,v,he,hKW,hK6,hwidth,hmap,ho,hsource,tail,
      keepPrevious,keepStep,refinement_clock t time,hJK,ha,hn,hy10,hv,hrelation,linear,choices,
      elo1,elo2,elo3,elo4,ehi1,ehi2,ehi3,ehi4,
      flo1,flo2,flo3,flo4,fhi1,fhi2,fhi3,fhi4,fifthBalance⟩
  exact ⟨refined,fifthBounds⟩

#check refine_supplied_one_ten_eighteen_incoming

theorem actual_one_ten_eighteen_incoming
    (t W U : Nat) (d : Nat → Nat) (hW : 5≤W) (hU : SelectedFourth U)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4=[1,10,18,U]) :
    (OneTenHighGrowingPrevious t W 1 U d ∧ IncomingHistory t W U d) ∧
      U≤columnSum d W 4+10 ∧ columnSum d W 4≤U+1 := by
  have history := actual_one_ten_high_growing_previous t W 1 U d hW
    (by decide) can word
  exact refine_supplied_one_ten_eighteen_incoming t W U d hU word history

#check actual_one_ten_eighteen_incoming

/- The two elementary prefix helpers are literal proof-text reuse from
NineNineThirteenReturnFifth, source a7799f8f; no new generic proof credit. -/
private theorem image_five
    (K W : Nat) (e d : Nat → Nat) (hW : 5≤W)
    (columns : ∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) :
    wordPrefix (nextColumns (columnSum e K) K) 5=wordPrefix (columnSum d W) 5 := by
  change [nextColumns (columnSum e K) K 0,nextColumns (columnSum e K) K 1,
    nextColumns (columnSum e K) K 2,nextColumns (columnSum e K) K 3,
    nextColumns (columnSum e K) K 4]=
    [columnSum d W 0,columnSum d W 1,columnSum d W 2,columnSum d W 3,columnSum d W 4]
  rw [columns 0 (by omega),columns 1 (by omega),columns 2 (by omega),
    columns 3 (by omega),columns 4 (by omega)]

private theorem extend_four
    (q : Nat → Nat) (p : List Nat) (word : wordPrefix q 4=p) :
    wordPrefix q 5=p++[q 4] := by
  have exactPrefix : wordPrefix q 5=wordPrefix q 4++[q 4] := rfl
  rw [word] at exactPrefix
  exact exactPrefix


private def ThreeStepTest (c U V eD eC eB : Nat) : Prop :=
  let C := forwardPrefix [1,10,18,U,V] eD
  let B := forwardPrefix C eC
  let A := forwardPrefix B eB
  C.take 3=[3,1,18] ∧
  B.take 4=[6,3,16,10+(1+9*c)/2] ∧
  A.take 4=[12,7,13,2+9*c]

/- The original 5,776-case statement is checked in 38 c/U blocks.
Each closed block has 152 V/boundary assignments. The final join uses only
the original finite domains. Diagnostic #check commands identify completed
declarations without altering any theorem or history contract. -/

private theorem three_step_checked_c0_u0 :
    ∀ V : Fin 19, ∀ eD eC eB : Fin 2,
      ThreeStepTest 0 0 V.val eD.val eC.val eB.val →
      (0=0 ∧ 0=11 ∧ 14≤V.val) ∨
      (0=1 ∧ 0=13 ∧ V.val≤1) := by
  unfold ThreeStepTest
  decide

#check three_step_checked_c0_u0

private theorem three_step_checked_c0_u1 :
    ∀ V : Fin 19, ∀ eD eC eB : Fin 2,
      ThreeStepTest 0 1 V.val eD.val eC.val eB.val →
      (0=0 ∧ 1=11 ∧ 14≤V.val) ∨
      (0=1 ∧ 1=13 ∧ V.val≤1) := by
  unfold ThreeStepTest
  decide

#check three_step_checked_c0_u1

private theorem three_step_checked_c0_u2 :
    ∀ V : Fin 19, ∀ eD eC eB : Fin 2,
      ThreeStepTest 0 2 V.val eD.val eC.val eB.val →
      (0=0 ∧ 2=11 ∧ 14≤V.val) ∨
      (0=1 ∧ 2=13 ∧ V.val≤1) := by
  unfold ThreeStepTest
  decide

#check three_step_checked_c0_u2

private theorem three_step_checked_c0_u3 :
    ∀ V : Fin 19, ∀ eD eC eB : Fin 2,
      ThreeStepTest 0 3 V.val eD.val eC.val eB.val →
      (0=0 ∧ 3=11 ∧ 14≤V.val) ∨
      (0=1 ∧ 3=13 ∧ V.val≤1) := by
  unfold ThreeStepTest
  decide

#check three_step_checked_c0_u3

private theorem three_step_checked_c0_u4 :
    ∀ V : Fin 19, ∀ eD eC eB : Fin 2,
      ThreeStepTest 0 4 V.val eD.val eC.val eB.val →
      (0=0 ∧ 4=11 ∧ 14≤V.val) ∨
      (0=1 ∧ 4=13 ∧ V.val≤1) := by
  unfold ThreeStepTest
  decide

#check three_step_checked_c0_u4

private theorem three_step_checked_c0_u5 :
    ∀ V : Fin 19, ∀ eD eC eB : Fin 2,
      ThreeStepTest 0 5 V.val eD.val eC.val eB.val →
      (0=0 ∧ 5=11 ∧ 14≤V.val) ∨
      (0=1 ∧ 5=13 ∧ V.val≤1) := by
  unfold ThreeStepTest
  decide

#check three_step_checked_c0_u5

private theorem three_step_checked_c0_u6 :
    ∀ V : Fin 19, ∀ eD eC eB : Fin 2,
      ThreeStepTest 0 6 V.val eD.val eC.val eB.val →
      (0=0 ∧ 6=11 ∧ 14≤V.val) ∨
      (0=1 ∧ 6=13 ∧ V.val≤1) := by
  unfold ThreeStepTest
  decide

#check three_step_checked_c0_u6

private theorem three_step_checked_c0_u7 :
    ∀ V : Fin 19, ∀ eD eC eB : Fin 2,
      ThreeStepTest 0 7 V.val eD.val eC.val eB.val →
      (0=0 ∧ 7=11 ∧ 14≤V.val) ∨
      (0=1 ∧ 7=13 ∧ V.val≤1) := by
  unfold ThreeStepTest
  decide

#check three_step_checked_c0_u7

private theorem three_step_checked_c0_u8 :
    ∀ V : Fin 19, ∀ eD eC eB : Fin 2,
      ThreeStepTest 0 8 V.val eD.val eC.val eB.val →
      (0=0 ∧ 8=11 ∧ 14≤V.val) ∨
      (0=1 ∧ 8=13 ∧ V.val≤1) := by
  unfold ThreeStepTest
  decide

#check three_step_checked_c0_u8

private theorem three_step_checked_c0_u9 :
    ∀ V : Fin 19, ∀ eD eC eB : Fin 2,
      ThreeStepTest 0 9 V.val eD.val eC.val eB.val →
      (0=0 ∧ 9=11 ∧ 14≤V.val) ∨
      (0=1 ∧ 9=13 ∧ V.val≤1) := by
  unfold ThreeStepTest
  decide

#check three_step_checked_c0_u9

private theorem three_step_checked_c0_u10 :
    ∀ V : Fin 19, ∀ eD eC eB : Fin 2,
      ThreeStepTest 0 10 V.val eD.val eC.val eB.val →
      (0=0 ∧ 10=11 ∧ 14≤V.val) ∨
      (0=1 ∧ 10=13 ∧ V.val≤1) := by
  unfold ThreeStepTest
  decide

#check three_step_checked_c0_u10

private theorem three_step_checked_c0_u11 :
    ∀ V : Fin 19, ∀ eD eC eB : Fin 2,
      ThreeStepTest 0 11 V.val eD.val eC.val eB.val →
      (0=0 ∧ 11=11 ∧ 14≤V.val) ∨
      (0=1 ∧ 11=13 ∧ V.val≤1) := by
  unfold ThreeStepTest
  decide

#check three_step_checked_c0_u11

private theorem three_step_checked_c0_u12 :
    ∀ V : Fin 19, ∀ eD eC eB : Fin 2,
      ThreeStepTest 0 12 V.val eD.val eC.val eB.val →
      (0=0 ∧ 12=11 ∧ 14≤V.val) ∨
      (0=1 ∧ 12=13 ∧ V.val≤1) := by
  unfold ThreeStepTest
  decide

#check three_step_checked_c0_u12

private theorem three_step_checked_c0_u13 :
    ∀ V : Fin 19, ∀ eD eC eB : Fin 2,
      ThreeStepTest 0 13 V.val eD.val eC.val eB.val →
      (0=0 ∧ 13=11 ∧ 14≤V.val) ∨
      (0=1 ∧ 13=13 ∧ V.val≤1) := by
  unfold ThreeStepTest
  decide

#check three_step_checked_c0_u13

private theorem three_step_checked_c0_u14 :
    ∀ V : Fin 19, ∀ eD eC eB : Fin 2,
      ThreeStepTest 0 14 V.val eD.val eC.val eB.val →
      (0=0 ∧ 14=11 ∧ 14≤V.val) ∨
      (0=1 ∧ 14=13 ∧ V.val≤1) := by
  unfold ThreeStepTest
  decide

#check three_step_checked_c0_u14

private theorem three_step_checked_c0_u15 :
    ∀ V : Fin 19, ∀ eD eC eB : Fin 2,
      ThreeStepTest 0 15 V.val eD.val eC.val eB.val →
      (0=0 ∧ 15=11 ∧ 14≤V.val) ∨
      (0=1 ∧ 15=13 ∧ V.val≤1) := by
  unfold ThreeStepTest
  decide

#check three_step_checked_c0_u15

private theorem three_step_checked_c0_u16 :
    ∀ V : Fin 19, ∀ eD eC eB : Fin 2,
      ThreeStepTest 0 16 V.val eD.val eC.val eB.val →
      (0=0 ∧ 16=11 ∧ 14≤V.val) ∨
      (0=1 ∧ 16=13 ∧ V.val≤1) := by
  unfold ThreeStepTest
  decide

#check three_step_checked_c0_u16

private theorem three_step_checked_c0_u17 :
    ∀ V : Fin 19, ∀ eD eC eB : Fin 2,
      ThreeStepTest 0 17 V.val eD.val eC.val eB.val →
      (0=0 ∧ 17=11 ∧ 14≤V.val) ∨
      (0=1 ∧ 17=13 ∧ V.val≤1) := by
  unfold ThreeStepTest
  decide

#check three_step_checked_c0_u17

private theorem three_step_checked_c0_u18 :
    ∀ V : Fin 19, ∀ eD eC eB : Fin 2,
      ThreeStepTest 0 18 V.val eD.val eC.val eB.val →
      (0=0 ∧ 18=11 ∧ 14≤V.val) ∨
      (0=1 ∧ 18=13 ∧ V.val≤1) := by
  unfold ThreeStepTest
  decide

#check three_step_checked_c0_u18

private theorem three_step_checked_c1_u0 :
    ∀ V : Fin 19, ∀ eD eC eB : Fin 2,
      ThreeStepTest 1 0 V.val eD.val eC.val eB.val →
      (1=0 ∧ 0=11 ∧ 14≤V.val) ∨
      (1=1 ∧ 0=13 ∧ V.val≤1) := by
  unfold ThreeStepTest
  decide

#check three_step_checked_c1_u0

private theorem three_step_checked_c1_u1 :
    ∀ V : Fin 19, ∀ eD eC eB : Fin 2,
      ThreeStepTest 1 1 V.val eD.val eC.val eB.val →
      (1=0 ∧ 1=11 ∧ 14≤V.val) ∨
      (1=1 ∧ 1=13 ∧ V.val≤1) := by
  unfold ThreeStepTest
  decide

#check three_step_checked_c1_u1

private theorem three_step_checked_c1_u2 :
    ∀ V : Fin 19, ∀ eD eC eB : Fin 2,
      ThreeStepTest 1 2 V.val eD.val eC.val eB.val →
      (1=0 ∧ 2=11 ∧ 14≤V.val) ∨
      (1=1 ∧ 2=13 ∧ V.val≤1) := by
  unfold ThreeStepTest
  decide

#check three_step_checked_c1_u2

private theorem three_step_checked_c1_u3 :
    ∀ V : Fin 19, ∀ eD eC eB : Fin 2,
      ThreeStepTest 1 3 V.val eD.val eC.val eB.val →
      (1=0 ∧ 3=11 ∧ 14≤V.val) ∨
      (1=1 ∧ 3=13 ∧ V.val≤1) := by
  unfold ThreeStepTest
  decide

#check three_step_checked_c1_u3

private theorem three_step_checked_c1_u4 :
    ∀ V : Fin 19, ∀ eD eC eB : Fin 2,
      ThreeStepTest 1 4 V.val eD.val eC.val eB.val →
      (1=0 ∧ 4=11 ∧ 14≤V.val) ∨
      (1=1 ∧ 4=13 ∧ V.val≤1) := by
  unfold ThreeStepTest
  decide

#check three_step_checked_c1_u4

private theorem three_step_checked_c1_u5 :
    ∀ V : Fin 19, ∀ eD eC eB : Fin 2,
      ThreeStepTest 1 5 V.val eD.val eC.val eB.val →
      (1=0 ∧ 5=11 ∧ 14≤V.val) ∨
      (1=1 ∧ 5=13 ∧ V.val≤1) := by
  unfold ThreeStepTest
  decide

#check three_step_checked_c1_u5

private theorem three_step_checked_c1_u6 :
    ∀ V : Fin 19, ∀ eD eC eB : Fin 2,
      ThreeStepTest 1 6 V.val eD.val eC.val eB.val →
      (1=0 ∧ 6=11 ∧ 14≤V.val) ∨
      (1=1 ∧ 6=13 ∧ V.val≤1) := by
  unfold ThreeStepTest
  decide

#check three_step_checked_c1_u6

private theorem three_step_checked_c1_u7 :
    ∀ V : Fin 19, ∀ eD eC eB : Fin 2,
      ThreeStepTest 1 7 V.val eD.val eC.val eB.val →
      (1=0 ∧ 7=11 ∧ 14≤V.val) ∨
      (1=1 ∧ 7=13 ∧ V.val≤1) := by
  unfold ThreeStepTest
  decide

#check three_step_checked_c1_u7

private theorem three_step_checked_c1_u8 :
    ∀ V : Fin 19, ∀ eD eC eB : Fin 2,
      ThreeStepTest 1 8 V.val eD.val eC.val eB.val →
      (1=0 ∧ 8=11 ∧ 14≤V.val) ∨
      (1=1 ∧ 8=13 ∧ V.val≤1) := by
  unfold ThreeStepTest
  decide

#check three_step_checked_c1_u8

private theorem three_step_checked_c1_u9 :
    ∀ V : Fin 19, ∀ eD eC eB : Fin 2,
      ThreeStepTest 1 9 V.val eD.val eC.val eB.val →
      (1=0 ∧ 9=11 ∧ 14≤V.val) ∨
      (1=1 ∧ 9=13 ∧ V.val≤1) := by
  unfold ThreeStepTest
  decide

#check three_step_checked_c1_u9

private theorem three_step_checked_c1_u10 :
    ∀ V : Fin 19, ∀ eD eC eB : Fin 2,
      ThreeStepTest 1 10 V.val eD.val eC.val eB.val →
      (1=0 ∧ 10=11 ∧ 14≤V.val) ∨
      (1=1 ∧ 10=13 ∧ V.val≤1) := by
  unfold ThreeStepTest
  decide

#check three_step_checked_c1_u10

private theorem three_step_checked_c1_u11 :
    ∀ V : Fin 19, ∀ eD eC eB : Fin 2,
      ThreeStepTest 1 11 V.val eD.val eC.val eB.val →
      (1=0 ∧ 11=11 ∧ 14≤V.val) ∨
      (1=1 ∧ 11=13 ∧ V.val≤1) := by
  unfold ThreeStepTest
  decide

#check three_step_checked_c1_u11

private theorem three_step_checked_c1_u12 :
    ∀ V : Fin 19, ∀ eD eC eB : Fin 2,
      ThreeStepTest 1 12 V.val eD.val eC.val eB.val →
      (1=0 ∧ 12=11 ∧ 14≤V.val) ∨
      (1=1 ∧ 12=13 ∧ V.val≤1) := by
  unfold ThreeStepTest
  decide

#check three_step_checked_c1_u12

private theorem three_step_checked_c1_u13 :
    ∀ V : Fin 19, ∀ eD eC eB : Fin 2,
      ThreeStepTest 1 13 V.val eD.val eC.val eB.val →
      (1=0 ∧ 13=11 ∧ 14≤V.val) ∨
      (1=1 ∧ 13=13 ∧ V.val≤1) := by
  unfold ThreeStepTest
  decide

#check three_step_checked_c1_u13

private theorem three_step_checked_c1_u14 :
    ∀ V : Fin 19, ∀ eD eC eB : Fin 2,
      ThreeStepTest 1 14 V.val eD.val eC.val eB.val →
      (1=0 ∧ 14=11 ∧ 14≤V.val) ∨
      (1=1 ∧ 14=13 ∧ V.val≤1) := by
  unfold ThreeStepTest
  decide

#check three_step_checked_c1_u14

private theorem three_step_checked_c1_u15 :
    ∀ V : Fin 19, ∀ eD eC eB : Fin 2,
      ThreeStepTest 1 15 V.val eD.val eC.val eB.val →
      (1=0 ∧ 15=11 ∧ 14≤V.val) ∨
      (1=1 ∧ 15=13 ∧ V.val≤1) := by
  unfold ThreeStepTest
  decide

#check three_step_checked_c1_u15

private theorem three_step_checked_c1_u16 :
    ∀ V : Fin 19, ∀ eD eC eB : Fin 2,
      ThreeStepTest 1 16 V.val eD.val eC.val eB.val →
      (1=0 ∧ 16=11 ∧ 14≤V.val) ∨
      (1=1 ∧ 16=13 ∧ V.val≤1) := by
  unfold ThreeStepTest
  decide

#check three_step_checked_c1_u16

private theorem three_step_checked_c1_u17 :
    ∀ V : Fin 19, ∀ eD eC eB : Fin 2,
      ThreeStepTest 1 17 V.val eD.val eC.val eB.val →
      (1=0 ∧ 17=11 ∧ 14≤V.val) ∨
      (1=1 ∧ 17=13 ∧ V.val≤1) := by
  unfold ThreeStepTest
  decide

#check three_step_checked_c1_u17

private theorem three_step_checked_c1_u18 :
    ∀ V : Fin 19, ∀ eD eC eB : Fin 2,
      ThreeStepTest 1 18 V.val eD.val eC.val eB.val →
      (1=0 ∧ 18=11 ∧ 14≤V.val) ∨
      (1=1 ∧ 18=13 ∧ V.val≤1) := by
  unfold ThreeStepTest
  decide

#check three_step_checked_c1_u18

private theorem three_step_checked :
    ∀ c : Fin 2, ∀ U V : Fin 19, ∀ eD eC eB : Fin 2,
      ThreeStepTest c.val U.val V.val eD.val eC.val eB.val →
      (c.val=0 ∧ U.val=11 ∧ 14≤V.val) ∨
      (c.val=1 ∧ U.val=13 ∧ V.val≤1) := by
  intro c U V eD eC eB
  have hc : c.val=0 ∨ c.val=1 := by
    have bound := c.isLt
    omega
  have hU : U.val=0 ∨ U.val=1 ∨ U.val=2 ∨ U.val=3 ∨ U.val=4 ∨ U.val=5 ∨ U.val=6 ∨ U.val=7 ∨ U.val=8 ∨ U.val=9 ∨ U.val=10 ∨ U.val=11 ∨ U.val=12 ∨ U.val=13 ∨ U.val=14 ∨ U.val=15 ∨ U.val=16 ∨ U.val=17 ∨ U.val=18 := by
    have bound := U.isLt
    omega
  rcases hc with hc | hc
  · rcases hU with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · simpa only [hc,h] using three_step_checked_c0_u0 V eD eC eB
    · simpa only [hc,h] using three_step_checked_c0_u1 V eD eC eB
    · simpa only [hc,h] using three_step_checked_c0_u2 V eD eC eB
    · simpa only [hc,h] using three_step_checked_c0_u3 V eD eC eB
    · simpa only [hc,h] using three_step_checked_c0_u4 V eD eC eB
    · simpa only [hc,h] using three_step_checked_c0_u5 V eD eC eB
    · simpa only [hc,h] using three_step_checked_c0_u6 V eD eC eB
    · simpa only [hc,h] using three_step_checked_c0_u7 V eD eC eB
    · simpa only [hc,h] using three_step_checked_c0_u8 V eD eC eB
    · simpa only [hc,h] using three_step_checked_c0_u9 V eD eC eB
    · simpa only [hc,h] using three_step_checked_c0_u10 V eD eC eB
    · simpa only [hc,h] using three_step_checked_c0_u11 V eD eC eB
    · simpa only [hc,h] using three_step_checked_c0_u12 V eD eC eB
    · simpa only [hc,h] using three_step_checked_c0_u13 V eD eC eB
    · simpa only [hc,h] using three_step_checked_c0_u14 V eD eC eB
    · simpa only [hc,h] using three_step_checked_c0_u15 V eD eC eB
    · simpa only [hc,h] using three_step_checked_c0_u16 V eD eC eB
    · simpa only [hc,h] using three_step_checked_c0_u17 V eD eC eB
    · simpa only [hc,h] using three_step_checked_c0_u18 V eD eC eB
  · rcases hU with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · simpa only [hc,h] using three_step_checked_c1_u0 V eD eC eB
    · simpa only [hc,h] using three_step_checked_c1_u1 V eD eC eB
    · simpa only [hc,h] using three_step_checked_c1_u2 V eD eC eB
    · simpa only [hc,h] using three_step_checked_c1_u3 V eD eC eB
    · simpa only [hc,h] using three_step_checked_c1_u4 V eD eC eB
    · simpa only [hc,h] using three_step_checked_c1_u5 V eD eC eB
    · simpa only [hc,h] using three_step_checked_c1_u6 V eD eC eB
    · simpa only [hc,h] using three_step_checked_c1_u7 V eD eC eB
    · simpa only [hc,h] using three_step_checked_c1_u8 V eD eC eB
    · simpa only [hc,h] using three_step_checked_c1_u9 V eD eC eB
    · simpa only [hc,h] using three_step_checked_c1_u10 V eD eC eB
    · simpa only [hc,h] using three_step_checked_c1_u11 V eD eC eB
    · simpa only [hc,h] using three_step_checked_c1_u12 V eD eC eB
    · simpa only [hc,h] using three_step_checked_c1_u13 V eD eC eB
    · simpa only [hc,h] using three_step_checked_c1_u14 V eD eC eB
    · simpa only [hc,h] using three_step_checked_c1_u15 V eD eC eB
    · simpa only [hc,h] using three_step_checked_c1_u16 V eD eC eB
    · simpa only [hc,h] using three_step_checked_c1_u17 V eD eC eB
    · simpa only [hc,h] using three_step_checked_c1_u18 V eD eC eB

#check three_step_checked

theorem actual_twelve_seven_thirteen_two_eleven_impossible
    (t W c : Nat) (d : Nat → Nat) (hW : 5≤W) (hc : c<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4=[12,7,13,2+9*c]) : False := by
  obtain ⟨e,K,he,hKW,_hwidth,hmap,_ho,_no,hsource⟩ :=
    actual_pzero_nongrowing_predecessor t W 0 0 0 1 c d hW
      (by decide) (by decide) (by decide) (by decide) hc can word
  change wordPrefix (columnSum e K) 4=[6,3,16,10+(1+9*c)/2] at hsource
  obtain ⟨f,J,F,g,L,U,first,second⟩ :=
    actual_six_three_high_two_predecessors (t-1) K 0 1
      (10+(1+9*c)/2) e (by omega) (by decide) (by decide) he hsource
  obtain ⟨hf,hJK,_fw,fmap,_fo,_fcurrent,fword,_fno⟩ := first
  obtain ⟨hg,hLJ,_gw,gmap,_go,_gcurrent,gword,_gno⟩ := second
  change wordPrefix (columnSum f J) 4=[3,1,18,F] at fword
  change wordPrefix (columnSum g L) 4=[1,10,18,U] at gword
  have ead := canonical_admissible _ _ _ he
  have fad := canonical_admissible _ _ _ hf
  have gad := canonical_admissible _ _ _ hg
  have Ubound := gad.2.2.1 3 (by omega)
  have Ucell := congrArg (fun s : List Nat => s.getD 3 0) gword
  change columnSum g L 3=U at Ucell
  rw [Ucell] at Ubound
  let V := columnSum g L 4
  have Vbound := gad.2.2.1 4 (by omega)
  change V≤18 at Vbound
  have gd5 := extend_four (columnSum g L) _ gword
  have fc5 := extend_four (columnSum f J) _ fword
  have eb5 := extend_four (columnSum e K) _ hsource
  have da5 := extend_four (columnSum d W) _ word
  have edgeD := (actual_forwardPrefix (columnSum g L) L 5 gad (by omega)).trans
    (image_five L J g f (by omega) gmap)
  rw [gd5] at edgeD
  change forwardPrefix [1,10,18,U,columnSum g L 4]
    (DecimalDigits.carry (columnSum g L) (L-5)) =
      wordPrefix (columnSum f J) 5 at edgeD
  have edgeC := (actual_forwardPrefix (columnSum f J) J 5 fad (by omega)).trans
    (image_five J K f e (by omega) fmap)
  have edgeB := (actual_forwardPrefix (columnSum e K) K 5 ead (by omega)).trans
    (image_five K W e d hW hmap)
  have bitD := DecimalDigits.carry_bounded (columnSum g L) L gad.2.2.1 (L-5) (by omega)
  have bitC := DecimalDigits.carry_bounded (columnSum f J) J fad.2.2.1 (J-5) (by omega)
  have bitB := DecimalDigits.carry_bounded (columnSum e K) K ead.2.2.1 (K-5) (by omega)
  have tested : ThreeStepTest c U V
      (DecimalDigits.carry (columnSum g L) (L-5))
      (DecimalDigits.carry (columnSum f J) (J-5))
      (DecimalDigits.carry (columnSum e K) (K-5)) := by
    unfold ThreeStepTest
    change
      (forwardPrefix [1,10,18,U,columnSum g L 4]
        (DecimalDigits.carry (columnSum g L) (L-5))).take 3=[3,1,18] ∧
      (forwardPrefix (forwardPrefix [1,10,18,U,columnSum g L 4]
        (DecimalDigits.carry (columnSum g L) (L-5)))
        (DecimalDigits.carry (columnSum f J) (J-5))).take 4=
          [6,3,16,10+(1+9*c)/2] ∧
      (forwardPrefix (forwardPrefix (forwardPrefix [1,10,18,U,columnSum g L 4]
        (DecimalDigits.carry (columnSum g L) (L-5)))
        (DecimalDigits.carry (columnSum f J) (J-5)))
        (DecimalDigits.carry (columnSum e K) (K-5))).take 4=[12,7,13,2+9*c]
    rw [edgeD,edgeC,edgeB,fc5,eb5,da5]
    exact ⟨rfl,rfl,rfl⟩
  have choices := three_step_checked ⟨c,hc⟩ ⟨U,by omega⟩ ⟨V,by omega⟩
    ⟨DecimalDigits.carry (columnSum g L) (L-5),by omega⟩
    ⟨DecimalDigits.carry (columnSum f J) (J-5),by omega⟩
    ⟨DecimalDigits.carry (columnSum e K) (K-5),by omega⟩ tested
  change (c=0 ∧ U=11 ∧ 14≤V) ∨ (c=1 ∧ U=13 ∧ V≤1) at choices
  have selected : SelectedFourth U := by
    unfold SelectedFourth
    rcases choices with h|h <;> omega
  have incoming := actual_one_ten_eighteen_incoming
    (((t-1)-1)-1) L U g (by omega) selected hg gword
  have bounds := incoming.2
  change U≤V+10 ∧ V≤U+1 at bounds
  rcases choices with h|h <;> omega

#print axioms refine_supplied_one_ten_eighteen_incoming
#print axioms actual_one_ten_eighteen_incoming
#print axioms actual_twelve_seven_thirteen_two_eleven_impossible

end P196.Actual196NongrowthAdjacency.OneTenEighteenIncoming
