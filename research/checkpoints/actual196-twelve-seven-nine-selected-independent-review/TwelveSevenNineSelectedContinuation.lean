import Lean
import P196.Actual196NongrowthAdjacency.FiveEightFiveFourEightIncoming

/-!
SOURCE_ONLY_UNCOMPILED. This continuation consumes the complete SAME
M234 history. The imported M234 candidate is itself native pending.
No actual occurrence or closed return invariant is asserted.
-/
namespace P196.Actual196NongrowthAdjacency.TwelveSevenNineSelectedContinuation
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open SevenColumn (NoOverflow OverflowTail)
open P196.Actual196NongrowthAdjacency.FiveEightFiveFourEightIncoming
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

macro "previous585[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.FiveEightFiveFourEightIncoming
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (supplier ++ n.getId))).raw⟩

private theorem singleton_nongrowing_source
    (k W a b c v x y z w : Nat) (d : Nat → Nat)
    (hW : 5≤W) (can : Canonical (orbit 196 k) d W)
    (word : wordPrefix (columnSum d W) 4=[a,b,c,v])
    (inverse : SevenColumn.prefixPredecessors [a,b,c,v]=[[x,y,z,w]])
    (hx : x≤8) :
    ∃ p L, Actual196FourteenSourceEighteenZeroReturn.SameNongrowingFourStep
      k W d p L [a,b,c,v] [x,y,z,w] := by
  obtain ⟨p,L,hp,ad,room,_bound,width,join,member⟩ :=
    previous585[previous_four_candidates] k W a b c v d hW can word
  rw [inverse] at member
  have source : wordPrefix (columnSum p L) 4=[x,y,z,w] := by simpa using member
  exact ⟨p,L,previous585[flat_step_of_prefix] k W L a b c v x y z w
    d p hp ad room (by omega) width join word source hx⟩

private theorem empty_inverse_impossible
    (k W a b c v : Nat) (d : Nat → Nat)
    (hW : 5≤W) (can : Canonical (orbit 196 k) d W)
    (word : wordPrefix (columnSum d W) 4=[a,b,c,v])
    (inverse : SevenColumn.prefixPredecessors [a,b,c,v]=[]) : False := by
  obtain ⟨_p,_L,_hp,_ad,_room,_bound,_width,_join,member⟩ :=
    previous585[previous_four_candidates] k W a b c v d hW can word
  rw [inverse] at member
  cases member

private theorem one_ten_eighteen_three_impossible
    (k W : Nat) (d : Nat → Nat) (hW : 5≤W)
    (can : Canonical (orbit 196 k) d W)
    (word : wordPrefix (columnSum d W) 4=[1,10,18,3]) : False := by
  exact empty_inverse_impossible k W 1 10 18 3 d hW can word (by decide)

private theorem three_one_seventeen_small_impossible
    (k W v : Nat) (d : Nat → Nat) (hW : 5≤W)
    (hv : v=7 ∨ v=8) (can : Canonical (orbit 196 k) d W)
    (word : wordPrefix (columnSum d W) 4=[3,1,17,v]) : False := by
  have inverse : SevenColumn.prefixPredecessors [3,1,17,v]=[[1,10,18,3]] := by
    rcases hv with rfl | rfl <;> decide
  obtain ⟨p,L,step⟩ := singleton_nongrowing_source
    k W 3 1 17 v 1 10 18 3 d hW can word inverse (by decide)
  have equalWidth := step.2.1
  exact one_ten_eighteen_three_impossible (k-1) L p (by omega)
    step.1 step.2.2.2.2.2.2.1

private theorem six_three_fourteen_upper_impossible
    (k W v : Nat) (d : Nat → Nat) (hW : 5≤W)
    (hv : v=16 ∨ v=17 ∨ v=18) (can : Canonical (orbit 196 k) d W)
    (word : wordPrefix (columnSum d W) 4=[6,3,14,v]) : False := by
  have inverse : SevenColumn.prefixPredecessors [6,3,14,v]=
      [[3,1,17,(v-1)/2]] := by
    rcases hv with rfl | rfl | rfl <;> decide
  obtain ⟨p,L,step⟩ := singleton_nongrowing_source
    k W 6 3 14 v 3 1 17 ((v-1)/2) d hW can word inverse (by decide)
  have equalWidth := step.2.1
  have small : (v-1)/2=7 ∨ (v-1)/2=8 := by
    rcases hv with rfl | rfl | rfl <;> decide
  exact three_one_seventeen_small_impossible (k-1) L ((v-1)/2) p
    (by omega) small step.1 step.2.2.2.2.2.2.1

private theorem one_ten_sixteen_eighteen_impossible
    (k W : Nat) (d : Nat → Nat) (hW : 5≤W)
    (can : Canonical (orbit 196 k) d W)
    (word : wordPrefix (columnSum d W) 4=[1,10,16,18]) : False := by
  exact empty_inverse_impossible k W 1 10 16 18 d hW can word (by decide)

private theorem three_one_fourteen_eighteen_impossible
    (k W : Nat) (d : Nat → Nat) (hW : 5≤W)
    (can : Canonical (orbit 196 k) d W)
    (word : wordPrefix (columnSum d W) 4=[3,1,14,18]) : False := by
  obtain ⟨p,L,step⟩ := singleton_nongrowing_source
    k W 3 1 14 18 1 10 16 18 d hW can word (by decide) (by decide)
  have equalWidth := step.2.1
  exact one_ten_sixteen_eighteen_impossible (k-1) L p (by omega)
    step.1 step.2.2.2.2.2.2.1

private theorem six_three_nine_eighteen_impossible
    (k W : Nat) (d : Nat → Nat) (hW : 5≤W)
    (can : Canonical (orbit 196 k) d W)
    (word : wordPrefix (columnSum d W) 4=[6,3,9,18]) : False := by
  obtain ⟨p,L,step⟩ := singleton_nongrowing_source
    k W 6 3 9 18 3 1 14 18 d hW can word (by decide) (by decide)
  have equalWidth := step.2.1
  exact three_one_fourteen_eighteen_impossible (k-1) L p (by omega)
    step.1 step.2.2.2.2.2.2.1

private theorem twelve_seven_nine_candidates
    (v : Nat) (hv : v=14 ∨ v=15 ∨ v=17 ∨ v=18)
    (s : List Nat) (member : s ∈ SevenColumn.prefixPredecessors [12,7,9,v]) :
    ((v=14 ∨ v=15) ∧ s=[6,3,9,17]) ∨
      s=[6,3,9,18] ∨
      ∃ w : Nat, (w=16 ∨ w=17 ∨ w=18) ∧ s=[6,3,14,w] := by
  rcases hv with rfl | rfl | rfl | rfl
  · have inverse : SevenColumn.prefixPredecessors [12,7,9,14]=
        [[6,3,9,17],[6,3,14,16]] := by decide
    rw [inverse] at member
    have choices : s=[6,3,9,17] ∨ s=[6,3,14,16] := by simpa using member
    rcases choices with first | second
    · exact Or.inl ⟨Or.inl rfl,first⟩
    · exact Or.inr (Or.inr ⟨16,Or.inl rfl,second⟩)
  · have inverse : SevenColumn.prefixPredecessors [12,7,9,15]=
        [[6,3,9,17],[6,3,14,17]] := by decide
    rw [inverse] at member
    have choices : s=[6,3,9,17] ∨ s=[6,3,14,17] := by simpa using member
    rcases choices with first | second
    · exact Or.inl ⟨Or.inr rfl,first⟩
    · exact Or.inr (Or.inr ⟨17,Or.inr (Or.inl rfl),second⟩)
  · have inverse : SevenColumn.prefixPredecessors [12,7,9,17]=
        [[6,3,9,18],[6,3,14,18]] := by decide
    rw [inverse] at member
    have choices : s=[6,3,9,18] ∨ s=[6,3,14,18] := by simpa using member
    rcases choices with first | second
    · exact Or.inr (Or.inl first)
    · exact Or.inr (Or.inr ⟨18,Or.inr (Or.inr rfl),second⟩)
  · have inverse : SevenColumn.prefixPredecessors [12,7,9,18]=
        [[6,3,14,18]] := by decide
    rw [inverse] at member
    have sole : s=[6,3,14,18] := by simpa using member
    exact Or.inr (Or.inr ⟨18,Or.inr (Or.inr rfl),sole⟩)

private theorem twelve_seven_nine_selected
    (k W v : Nat) (d : Nat → Nat) (hW : 5≤W)
    (hv : v=14 ∨ v=15 ∨ v=17 ∨ v=18)
    (can : Canonical (orbit 196 k) d W)
    (word : wordPrefix (columnSum d W) 4=[12,7,9,v]) :
    (v=14 ∨ v=15) ∧
    ∃ p L, Actual196FourteenSourceEighteenZeroReturn.SameNongrowingFourStep
      k W d p L [12,7,9,v] [6,3,9,17] := by
  obtain ⟨p,L,hp,ad,room,_bound,width,join,member⟩ :=
    previous585[previous_four_candidates] k W 12 7 9 v d hW can word
  have selected : (v=14 ∨ v=15) ∧ wordPrefix (columnSum p L) 4=[6,3,9,17] := by
    rcases twelve_seven_nine_candidates v hv (wordPrefix (columnSum p L) 4) member with
      good | bad18 | ⟨w,hw,bad14⟩
    · exact good
    · have step := previous585[flat_step_of_prefix] k W L 12 7 9 v 6 3 9 18
        d p hp ad room (by omega) width join word bad18 (by decide)
      have equalWidth := step.2.1
      exact False.elim (six_three_nine_eighteen_impossible (k-1) L p (by omega) hp bad18)
    · have step := previous585[flat_step_of_prefix] k W L 12 7 9 v 6 3 14 w
        d p hp ad room (by omega) width join word bad14 (by decide)
      have equalWidth := step.2.1
      exact False.elim (six_three_fourteen_upper_impossible (k-1) L w p (by omega) hw hp bad14)
  exact ⟨selected.1,p,L,previous585[flat_step_of_prefix] k W L 12 7 9 v 6 3 9 17
    d p hp ad room (by omega) width join word selected.2 (by decide)⟩

private theorem six_three_nine_seventeen_selected
    (k W : Nat) (d : Nat → Nat) (hW : 5≤W)
    (can : Canonical (orbit 196 k) d W)
    (word : wordPrefix (columnSum d W) 4=[6,3,9,17]) :
    ∃ p L, Actual196FourteenSourceEighteenZeroReturn.SameNongrowingFourStep
      k W d p L [6,3,9,17] [3,1,9,18] := by
  obtain ⟨p,L,hp,ad,room,_bound,width,join,member⟩ :=
    previous585[previous_four_candidates] k W 6 3 9 17 d hW can word
  have inverse : SevenColumn.prefixPredecessors [6,3,9,17]=
      [[3,1,9,18],[3,1,14,18]] := by decide
  rw [inverse] at member
  have choices : wordPrefix (columnSum p L) 4=[3,1,9,18] ∨
      wordPrefix (columnSum p L) 4=[3,1,14,18] := by simpa using member
  have source : wordPrefix (columnSum p L) 4=[3,1,9,18] := by
    rcases choices with good | bad
    · exact good
    · have step := previous585[flat_step_of_prefix] k W L 6 3 9 17 3 1 14 18
        d p hp ad room (by omega) width join word bad (by decide)
      have equalWidth := step.2.1
      exact False.elim (three_one_fourteen_eighteen_impossible (k-1) L p (by omega) hp bad)
  exact ⟨p,L,previous585[flat_step_of_prefix] k W L 6 3 9 17 3 1 9 18
    d p hp ad room (by omega) width join word source (by decide)⟩

private theorem three_one_nine_eighteen_selected
    (k W : Nat) (d : Nat → Nat) (hW : 5≤W)
    (can : Canonical (orbit 196 k) d W)
    (word : wordPrefix (columnSum d W) 4=[3,1,9,18]) :
    ∃ p L, Actual196FourteenSourceEighteenZeroReturn.SameNongrowingFourStep
      k W d p L [3,1,9,18] [1,10,14,8] := by
  exact singleton_nongrowing_source
    k W 3 1 9 18 1 10 14 8 d hW can word (by decide) (by decide)

private theorem one_ten_fourteen_eight_candidates
    (s : List Nat) (member : s ∈ SevenColumn.prefixPredecessors [1,10,14,8]) :
    ∃ b u : Nat, b<2 ∧ u<2 ∧ s=[10,18,5+9*b,3+9*u] := by
  have inverse : SevenColumn.prefixPredecessors [1,10,14,8]=
      [[10,18,5,3],[10,18,5,12],[10,18,14,3],[10,18,14,12]] := by decide
  rw [inverse] at member
  have choices : s=[10,18,5,3] ∨ s=[10,18,5,12] ∨
      s=[10,18,14,3] ∨ s=[10,18,14,12] := by simpa using member
  rcases choices with first | second | third | fourth
  · exact ⟨0,0,by decide,by decide,first⟩
  · exact ⟨0,1,by decide,by decide,second⟩
  · exact ⟨1,0,by decide,by decide,third⟩
  · exact ⟨1,1,by decide,by decide,fourth⟩

private theorem one_ten_fourteen_eight_growing
    (k W : Nat) (d : Nat → Nat) (hW : 5≤W)
    (can : Canonical (orbit 196 k) d W)
    (word : wordPrefix (columnSum d W) 4=[1,10,14,8]) :
    ∃ (p : Nat → Nat) (L b u : Nat), b<2 ∧ u<2 ∧
      SameGrowingFourStep k W d p L [1,10,14,8] [10,18,5+9*b,3+9*u] ∧ 5≤L := by
  obtain ⟨p,L,hp,ad,room,_bound,width,join,member⟩ :=
    previous585[previous_four_candidates] k W 1 10 14 8 d hW can word
  obtain ⟨b,u,bbit,ubit,source⟩ :=
    one_ten_fourteen_eight_candidates (wordPrefix (columnSum p L) 4) member
  let q := columnSum p L
  obtain ⟨head,_second,_third,fourth⟩ :=
    previous585[four_entries] q 10 18 (5+9*b) (3+9*u) source
  have growing := previous585[large_head_grows] q L ad (by omega) (by omega)
  have growWidth : L+1=W := by simpa [nextWidth,growing] using width
  have room5 : 5≤L := by
    by_cases large : 5≤L
    · exact large
    · have mirror := ad.2.2.2.1 0 (by omega)
      rw [show L-1-0=3 by omega,head,fourth] at mirror
      omega
  have image := (Actual196FourteenSourceEighteenZeroReturn.image_four
    q L W d (by omega) join).trans word
  have tail := (Actual196FourteenSourceEighteenZeroReturn.growing_four_frame
    1 10 14 8 (by decide) (by decide) q L ad room growing image).2
  exact ⟨p,L,b,u,bbit,ubit,⟨hp,ad,room,growWidth,width,join,growing,word,source,tail⟩,room5⟩

private theorem ten_eighteen_five_fourteen_inverse
    (b u : Nat) (hb : b<2) (hu : u<2) :
    SevenColumn.prefixPredecessors [10,18,5+9*b,3+9*u]=
      [[5,9,2+5*b,11-10*b+5*u]] := by
  rcases previous585[bit_cases] b hb with rfl | rfl <;>
    rcases previous585[bit_cases] u hu with rfl | rfl <;> decide

private theorem ten_eighteen_five_fourteen_nongrowing
    (k W b u : Nat) (d : Nat → Nat) (hW : 5≤W)
    (hb : b<2) (hu : u<2)
    (can : Canonical (orbit 196 k) d W)
    (word : wordPrefix (columnSum d W) 4=[10,18,5+9*b,3+9*u]) :
    ∃ p L, Actual196FourteenSourceEighteenZeroReturn.SameNongrowingFourStep
      k W d p L [10,18,5+9*b,3+9*u] [5,9,2+5*b,11-10*b+5*u] := by
  exact singleton_nongrowing_source k W 10 18 (5+9*b) (3+9*u)
    5 9 (2+5*b) (11-10*b+5*u) d hW can word
    (ten_eighteen_five_fourteen_inverse b u hb hu) (by decide)

private theorem prefix_physical_ports
    (q : Nat → Nat) (L s0 s1 s2 s3 l1 l2 l3 l4 m h1 h2 h3 : Nat)
    (ad : Admissible L q) (room : 4≤L)
    (word : wordPrefix q 4=[s0,s1,s2,s3]) (mode : carry q L=m)
    (a1 : (s0+0)/10=l1) (a2 : (s1+l1)/10=l2)
    (a3 : (s2+l2)/10=l3) (a4 : (s3+l3)/10=l4)
    (scalar : ∀ e u v w : Nat, e≤1 → u≤1 → v≤1 → w≤1 →
      u=(s1+v)/10 → v=(s2+w)/10 → w=(s3+e)/10 →
      u=h1 ∧ v=h2 ∧ w=h3) :
    ∃ e : Nat, e<2 ∧ CarryPorts q L [0,l1,l2,l3,l4] [m,h1,h2,h3,e] := by
  obtain ⟨head,second,third,fourth⟩ := previous585[four_entries] q s0 s1 s2 s3 word
  have low1 : carry q 1=l1 := by
    change (q 0+0)/10=l1
    rw [head]
    exact a1
  have low2 : carry q 2=l2 := by
    change (q 1+carry q 1)/10=l2
    rw [second,low1]
    exact a2
  have low3 : carry q 3=l3 := by
    change (q 2+carry q 2)/10=l3
    rw [third,low2]
    exact a3
  have low4 : carry q 4=l4 := by
    change (q 3+carry q 3)/10=l4
    rw [fourth,low3]
    exact a4
  let e := carry q (L-4)
  let u := carry q (L-1)
  let v := carry q (L-2)
  let w := carry q (L-3)
  have ebit : e≤1 := carry_bounded q L ad.2.2.1 (L-4) (Nat.sub_le L 4)
  have ubit : u≤1 := carry_bounded q L ad.2.2.1 (L-1) (Nat.sub_le L 1)
  have vbit : v≤1 := carry_bounded q L ad.2.2.1 (L-2) (Nat.sub_le L 2)
  have wbit : w≤1 := carry_bounded q L ad.2.2.1 (L-3) (Nat.sub_le L 3)
  have rec1 := fiveEightAccepted[high_transition] q L 1 ad (by omega)
  have rec2 := fiveEightAccepted[high_transition] q L 2 ad (by omega)
  have rec3 := fiveEightAccepted[high_transition] q L 3 ad (by omega)
  change u=(q 1+v)/10 at rec1
  change v=(q 2+w)/10 at rec2
  change w=(q 3+e)/10 at rec3
  rw [second] at rec1
  rw [third] at rec2
  rw [fourth] at rec3
  obtain ⟨high1,high2,high3⟩ := scalar e u v w ebit ubit vbit wbit rec1 rec2 rec3
  have lows : [carry q 0,carry q 1,carry q 2,carry q 3,carry q 4]=[0,l1,l2,l3,l4] := by
    simp only [show carry q 0=0 from rfl,low1,low2,low3,low4]
  have highs : [carry q L,carry q (L-1),carry q (L-2),carry q (L-3),carry q (L-4)]=[m,h1,h2,h3,e] := by
    change [carry q L,u,v,w,e]=[m,h1,h2,h3,e]
    rw [mode,high1,high2,high3]
  exact ⟨e,by omega,lows,highs⟩

private theorem nongrowing_fourth_port_equation
    (q : Nat → Nat) (L l1 l2 l3 l4 h1 h2 h3 e x y : Nat)
    (ad : Admissible L q) (room : 4≤L)
    (ports : CarryPorts q L [0,l1,l2,l3,l4] [0,h1,h2,h3,e])
    (fourth : q 3=x) (emitted : nextColumns q L 3=y) :
    y+10*(l4+h3)=2*x+l3+e := by
  have mode := congrArg (fun xs : List Nat => xs.getD 0 0) ports.2
  have low3 := congrArg (fun xs : List Nat => xs.getD 3 0) ports.1
  have low4 := congrArg (fun xs : List Nat => xs.getD 4 0) ports.1
  have high3 := congrArg (fun xs : List Nat => xs.getD 3 0) ports.2
  have high4 := congrArg (fun xs : List Nat => xs.getD 4 0) ports.2
  change carry q L=0 at mode
  change carry q 3=l3 at low3
  change carry q 4=l4 at low4
  change carry q (L-3)=h3 at high3
  change carry q (L-4)=e at high4
  have cell := fiveEightAccepted[ng_cell] q L 3 l3 h3 y ad (by omega) mode low3 high3 emitted
  have eq : y+10*(carry q 4+h3)=2*q 3+l3+carry q (L-4) := cell.2.2.2.2.2
  rw [low4,fourth,high4] at eq
  exact eq

private theorem six_three_nine_ports
    (q : Nat → Nat) (L v : Nat) (ad : Admissible L q) (room : 4≤L)
    (hv : v=14 ∨ v=15) (word : wordPrefix q 4=[6,3,9,17])
    (mode : carry q L=0) (emitted : nextColumns q L 3=v) :
    CarryPorts q L [0,0,0,0,1] [0,0,1,1,v-14] := by
  obtain ⟨e,_ebit,ports⟩ := prefix_physical_ports q L 6 3 9 17 0 0 0 1 0 0 1 1
    ad room word mode (by decide) (by decide) (by decide) (by decide)
    (by intro e u s w _he _hu _hs _hw _h1 _h2 _h3; omega)
  have fourth := (previous585[four_entries] q 6 3 9 17 word).2.2.2
  have eq := nongrowing_fourth_port_equation q L 0 0 0 1 0 1 1 e 17 v
    ad room ports fourth emitted
  have value : e=v-14 := by rcases hv with rfl | rfl <;> omega
  rw [value] at ports
  exact ports

private theorem three_one_nine_ports
    (q : Nat → Nat) (L : Nat) (ad : Admissible L q) (room : 4≤L)
    (word : wordPrefix q 4=[3,1,9,18])
    (mode : carry q L=0) (emitted : nextColumns q L 3=17) :
    CarryPorts q L [0,0,0,0,1] [0,0,1,1,1] := by
  obtain ⟨e,_ebit,ports⟩ := prefix_physical_ports q L 3 1 9 18 0 0 0 1 0 0 1 1
    ad room word mode (by decide) (by decide) (by decide) (by decide)
    (by intro e u s w _he _hu _hs _hw _h1 _h2 _h3; omega)
  have fourth := (previous585[four_entries] q 3 1 9 18 word).2.2.2
  have eq := nongrowing_fourth_port_equation q L 0 0 0 1 0 1 1 e 18 17
    ad room ports fourth emitted
  have value : e=1 := by omega
  rw [value] at ports
  exact ports

private theorem one_ten_fourteen_ports
    (q : Nat → Nat) (L : Nat) (ad : Admissible L q) (room : 4≤L)
    (word : wordPrefix q 4=[1,10,14,8])
    (mode : carry q L=0) (emitted : nextColumns q L 3=18) :
    CarryPorts q L [0,0,1,1,0] [0,1,1,0,1] := by
  obtain ⟨e,_ebit,ports⟩ := prefix_physical_ports q L 1 10 14 8 0 1 1 0 0 1 1 0
    ad room word mode (by decide) (by decide) (by decide) (by decide)
    (by intro e u s w _he _hu _hs _hw _h1 _h2 _h3; omega)
  have fourth := (previous585[four_entries] q 1 10 14 8 word).2.2.2
  have eq := nongrowing_fourth_port_equation q L 0 1 1 0 1 1 0 e 8 18
    ad room ports fourth emitted
  have value : e=1 := by omega
  rw [value] at ports
  exact ports

private theorem terminal_bit_arithmetic
    (b u : Nat) (hb : b<2) (hu : u<2) :
    (5+9*b+1)/10=b ∧ (3+9*u+b)/10=u ∧
      (11-10*b+5*u)/10=1-b := by
  rcases previous585[bit_cases] b hb with rfl | rfl <;>
    rcases previous585[bit_cases] u hu with rfl | rfl <;> decide

private theorem ten_eighteen_ports
    (q : Nat → Nat) (L b u : Nat) (ad : Admissible L q) (room : 4≤L)
    (hb : b<2) (hu : u<2)
    (word : wordPrefix q 4=[10,18,5+9*b,3+9*u]) (mode : carry q L=1) :
    ∃ e : Nat, e<2 ∧ CarryPorts q L [0,1,1,b,u] [1,1,b,u,e] := by
  have ar := terminal_bit_arithmetic b u hb hu
  exact prefix_physical_ports q L 10 18 (5+9*b) (3+9*u) 1 1 b u 1 1 b u
    ad room word mode (by decide) (by decide) ar.1 ar.2.1
    (by
      intro e x y z _he _hx _hy _hz _h1 _h2 _h3
      rcases previous585[bit_cases] b hb with rfl | rfl <;>
        rcases previous585[bit_cases] u hu with rfl | rfl <;> omega)

private theorem five_nine_outlet_scalar
    (b u e : Nat) (hb : b<2) (hu : u<2)
    (eq : (3+9*u)+10*((1-b)+(1-b))=2*(11-10*b+5*u)+0+e) :
    e=1-u := by
  rcases previous585[bit_cases] b hb with rfl | rfl <;>
    rcases previous585[bit_cases] u hu with rfl | rfl <;> omega

private theorem five_nine_ports
    (q : Nat → Nat) (L b u : Nat) (ad : Admissible L q) (room : 4≤L)
    (hb : b<2) (hu : u<2)
    (word : wordPrefix q 4=[5,9,2+5*b,11-10*b+5*u])
    (mode : carry q L=0) (emitted : nextColumns q L 3=3+9*u) :
    CarryPorts q L [0,0,0,0,1-b] [0,0,0,1-b,1-u] := by
  have ar := terminal_bit_arithmetic b u hb hu
  have low3 : (2+5*b+0)/10=0 := by
    rcases previous585[bit_cases] b hb with rfl | rfl <;> decide
  obtain ⟨e,_ebit,ports⟩ := prefix_physical_ports
    q L 5 9 (2+5*b) (11-10*b+5*u) 0 0 0 (1-b) 0 0 0 (1-b)
    ad room word mode (by decide) (by decide) low3 ar.2.2
    (by
      intro e x y z _he _hx _hy _hz _h1 _h2 _h3
      rcases previous585[bit_cases] b hb with rfl | rfl <;>
        rcases previous585[bit_cases] u hu with rfl | rfl <;> omega)
  have fourth := (previous585[four_entries] q 5 9 (2+5*b) (11-10*b+5*u) word).2.2.2
  have eq := nongrowing_fourth_port_equation q L 0 0 0 (1-b) 0 0 (1-b)
    e (11-10*b+5*u) (3+9*u) ad room ports fourth emitted
  have value := five_nine_outlet_scalar b u e hb hu eq
  rw [value] at ports
  exact ports

private theorem two_terminal_rows_width
    (q s : Nat → Nat) (K T b u : Nat) (room : 5≤K) (same : T=K)
    (qa : Admissible K q) (sa : Admissible T s)
    (qw : wordPrefix q 4=[10,18,5+9*b,3+9*u])
    (sw : wordPrefix s 4=[5,9,2+5*b,11-10*b+5*u]) : 7≤K := by
  obtain ⟨_qh,_qs,qt,qf⟩ := previous585[four_entries] q 10 18 (5+9*b) (3+9*u) qw
  have st := (previous585[four_entries] s 5 9 (2+5*b) (11-10*b+5*u) sw).2.2.1
  by_cases large : 7≤K
  · exact large
  · have small : K=5 ∨ K=6 := by omega
    rcases small with five | six
    · have qp := qa.2.2.2.2 2 (by omega) (by omega)
      have sp := sa.2.2.2.2 2 (by omega) (by omega)
      rw [qt] at qp
      rw [st] at sp
      omega
    · have mirror := qa.2.2.2.1 2 (by omega)
      rw [show K-1-2=3 by omega,qt,qf] at mirror
      omega

private theorem one_ten_ports_width_ne_eight
    (q : Nat → Nat) (L : Nat)
    (ports : CarryPorts q L [0,0,1,1,0] [0,1,1,0,1]) : L≠8 := by
  intro eight
  have low := congrArg (fun xs : List Nat => xs.getD 4 0) ports.1
  have high := congrArg (fun xs : List Nat => xs.getD 4 0) ports.2
  change carry q 4=0 at low
  change carry q (L-4)=1 at high
  rw [show L-4=4 by omega,low] at high
  exact Nat.zero_ne_one high

/-- The selected original fourth value and five SAME actual earlier rows. -/
def TwelveSevenNineHistory (k W v : Nat) (d : Nat → Nat) : Prop :=
    (v=14 ∨ v=15) ∧ 6≤k ∧ 9≤W ∧
    ∃ (p : Nat → Nat) (L : Nat),
      Actual196FourteenSourceEighteenZeroReturn.SameNongrowingFourStep
        k W d p L [12,7,9,v] [6,3,9,17] ∧
      CarryPorts (columnSum p L) L [0,0,0,0,1] [0,0,1,1,v-14] ∧
      ∃ (f : Nat → Nat) (J : Nat),
        Actual196FourteenSourceEighteenZeroReturn.SameNongrowingFourStep
          (k-1) L p f J [6,3,9,17] [3,1,9,18] ∧
        CarryPorts (columnSum f J) J [0,0,0,0,1] [0,0,1,1,1] ∧
        ∃ (g : Nat → Nat) (H : Nat),
          Actual196FourteenSourceEighteenZeroReturn.SameNongrowingFourStep
            ((k-1)-1) J f g H [3,1,9,18] [1,10,14,8] ∧
          CarryPorts (columnSum g H) H [0,0,1,1,0] [0,1,1,0,1] ∧
          ∃ (h : Nat → Nat) (K b u e : Nat), b<2 ∧ u<2 ∧ e<2 ∧
            SameGrowingFourStep (((k-1)-1)-1) H g h K
              [1,10,14,8] [10,18,5+9*b,3+9*u] ∧
            CarryPorts (columnSum h K) K [0,1,1,b,u] [1,1,b,u,e] ∧
            ∃ (s : Nat → Nat) (T : Nat),
              Actual196FourteenSourceEighteenZeroReturn.SameNongrowingFourStep
                ((((k-1)-1)-1)-1) K h s T
                [10,18,5+9*b,3+9*u] [5,9,2+5*b,11-10*b+5*u] ∧
              CarryPorts (columnSum s T) T [0,0,0,0,1-b] [0,0,0,1-b,1-u] ∧
              8≤T ∧ T+1=W ∧ 0<((((k-1)-1)-1)-1)-1

theorem actual196_twelve_seven_nine_selected_history
    (k W v : Nat) (d : Nat → Nat) (hW : 5≤W)
    (hv : v=14 ∨ v=15 ∨ v=17 ∨ v=18)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4=[12,7,9,v]) :
    TwelveSevenNineHistory k W v d := by
  obtain ⟨selected,p,L,first⟩ := twelve_seven_nine_selected k W v d hW hv hcanon hprefix
  have firstCopy := first
  obtain ⟨canP,equalP,_nextP,joinP,flatP,_curP,wordP,_relP⟩ := firstCopy
  have adP := canonical_admissible _ _ _ canP
  have fourth := (previous585[four_entries] (columnSum d W) 12 7 9 v hprefix).2.2.2
  have portsP := six_three_nine_ports (columnSum p L) L v adP (by omega)
    selected wordP flatP ((joinP 3 (by omega)).trans fourth)
  obtain ⟨f,J,second⟩ := six_three_nine_seventeen_selected (k-1) L p (by omega) canP wordP
  have secondCopy := second
  obtain ⟨canF,equalF,_nextF,joinF,flatF,_curF,wordF,_relF⟩ := secondCopy
  have adF := canonical_admissible _ _ _ canF
  have fourthP := (previous585[four_entries] (columnSum p L) 6 3 9 17 wordP).2.2.2
  have portsF := three_one_nine_ports (columnSum f J) J adF (by omega)
    wordF flatF ((joinF 3 (by omega)).trans fourthP)
  obtain ⟨g,H,third⟩ := three_one_nine_eighteen_selected ((k-1)-1) J f
    (by omega) canF wordF
  have thirdCopy := third
  obtain ⟨canG,equalG,_nextG,joinG,flatG,_curG,wordG,_relG⟩ := thirdCopy
  have adG := canonical_admissible _ _ _ canG
  have fourthF := (previous585[four_entries] (columnSum f J) 3 1 9 18 wordF).2.2.2
  have portsG := one_ten_fourteen_ports (columnSum g H) H adG (by omega)
    wordG flatG ((joinG 3 (by omega)).trans fourthF)
  obtain ⟨h,K,b,u,bbit,ubit,fourthStep,roomK⟩ :=
    one_ten_fourteen_eight_growing (((k-1)-1)-1) H g (by omega) canG wordG
  have fourthCopy := fourthStep
  obtain ⟨canH,adH,roomH,growH,_nextH,_joinH,modeH,_curH,wordH,_tailH⟩ := fourthCopy
  obtain ⟨e,ebit,portsH⟩ := ten_eighteen_ports (columnSum h K) K b u
    adH roomH bbit ubit wordH modeH
  obtain ⟨s,T,fifth⟩ := ten_eighteen_five_fourteen_nongrowing
    ((((k-1)-1)-1)-1) K b u h roomK bbit ubit canH wordH
  have fifthCopy := fifth
  obtain ⟨canS,equalS,_nextS,joinS,modeS,_curS,wordS,_relS⟩ := fifthCopy
  have adS := canonical_admissible _ _ _ canS
  have fourthH := (previous585[four_entries] (columnSum h K) 10 18
    (5+9*b) (3+9*u) wordH).2.2.2
  have portsS := five_nine_ports (columnSum s T) T b u adS (by omega)
    bbit ubit wordS modeS ((joinS 3 (by omega)).trans fourthH)
  have terminalRoom := two_terminal_rows_width (columnSum h K) (columnSum s T)
    K T b u roomK equalS adH adS wordH wordS
  have notEight := one_ten_ports_width_ne_eight (columnSum g H) H portsG
  have oldestRoom : 8≤T := by omega
  have drop : T+1=W := by omega
  have positive := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    (((((k-1)-1)-1)-1)-1) T s (by omega) canS
  exact ⟨selected,by omega,by omega,p,L,first,portsP,f,J,second,portsF,
    g,H,third,portsG,h,K,b,u,e,bbit,ubit,ebit,fourthStep,portsH,
    s,T,fifth,portsS,oldestRoom,drop,positive⟩

/-- Every field and witness of the full M234 history is retained before the selection. -/
def FiveEightFiveSelectedHistory (k W r : Nat) (d : Nat → Nat) : Prop :=
    5≤k ∧ 10≤W ∧
    ∃ (p : Nat → Nat) (L c e : Nat),
      c<2 ∧ e<2 ∧
      SameGrowingFourStep k W d p L [5,8,5,4+4*r] [14,3,11,2+4*r+9*c] ∧
      CarryPorts (columnSum p L) L [0,1,0,1,c] [1,0,1,c,e] ∧
      ∃ (f : Nat → Nat) (J : Nat),
        Actual196FourteenSourceEighteenZeroReturn.SameNongrowingFourStep
          (k-1) L p f J [14,3,11,2+4*r+9*c] [7,1,15,10+2*r+5*c] ∧
        CarryPorts (columnSum f J) J [0,0,0,1,1] [0,0,1,1,1-c] ∧
        ∃ (g : Nat → Nat) (H : Nat),
          Actual196FourteenSourceEighteenZeroReturn.SameNongrowingFourStep
            ((k-1)-1) J f g H [7,1,15,10+2*r+5*c] [3,10,17,4+r+3*c] ∧
          CarryPorts (columnSum g H) H [0,0,1,1,0] [0,1,1,0,1-c] ∧
          ∃ (h : Nat → Nat) (K z : Nat),
            z<2 ∧ SameGrowingFourStep (((k-1)-1)-1) H g h K
              [3,10,17,4+r+3*c] [12,7,9,14+r+3*c] ∧
            CarryPorts (columnSum h K) K [0,1,0,0,1] [1,0,1,1,z] ∧
            8≤K ∧ K+2=W ∧ 0<(((k-1)-1)-1)-1 ∧
            c=0 ∧ 10≤k ∧ 11≤W ∧
            TwelveSevenNineHistory (((k-1)-1)-1-1) K (14+r+3*c) h

private theorem terminal_fourth_cases
    (r c : Nat) (hr : r<2) (hc : c<2) :
    14+r+3*c=14 ∨ 14+r+3*c=15 ∨ 14+r+3*c=17 ∨ 14+r+3*c=18 := by
  rcases previous585[bit_cases] r hr with rfl | rfl <;>
    rcases previous585[bit_cases] c hc with rfl | rfl <;> decide

theorem five_eight_five_history_selected
    (k W r : Nat) (d : Nat → Nat) (hr : r<2)
    (base : FiveEightFiveFourEightHistory k W r d) :
    FiveEightFiveSelectedHistory k W r d := by
  obtain ⟨clock,wide,p,L,c,e,cbit,ebit,first,portsP,
    f,J,second,portsF,g,H,third,portsG,h,K,z,zbit,last,portsH,
    oldestRoom,drop,positive⟩ := base
  have lastCopy := last
  obtain ⟨canH,_adH,_roomH,_widthH,_nextH,_joinH,_modeH,_curH,wordH,_tailH⟩ := lastCopy
  have continuation := actual196_twelve_seven_nine_selected_history
    ((((k-1)-1)-1)-1) K (14+r+3*c) h (by omega)
    (terminal_fourth_cases r c hr cbit) canH wordH
  have selected := continuation.1
  have cutZero : c=0 := by omega
  have earlierClock := continuation.2.1
  have earlierWidth := continuation.2.2.1
  exact ⟨clock,wide,p,L,c,e,cbit,ebit,first,portsP,
    f,J,second,portsF,g,H,third,portsG,h,K,z,zbit,last,portsH,
    oldestRoom,drop,positive,cutZero,by omega,by omega,continuation⟩

theorem actual196_five_eight_five_selected_history
    (k W r : Nat) (d : Nat → Nat) (hW : 4≤W) (hr : r<2)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4=[5,8,5,4+4*r]) :
    FiveEightFiveSelectedHistory k W r d := by
  exact five_eight_five_history_selected k W r d hr
    (actual196_five_eight_five_four_eight_history k W r d hW hr hcanon hprefix)

#print axioms actual196_twelve_seven_nine_selected_history
#print axioms five_eight_five_history_selected
#print axioms actual196_five_eight_five_selected_history

end P196.Actual196NongrowthAdjacency.TwelveSevenNineSelectedContinuation
