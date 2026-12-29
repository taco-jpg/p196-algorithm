import Lean
import P196.Actual196NongrowthAdjacency.FiveNineUpperSmallIncomingProfile
import P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal
import P196.Actual196TwoFourteenPZeroAOneFiveNineEleven

/-!
SOURCE_ONLY_UNCOMPILED. The common actual [5,8,5,4+4*r] family retains
the SAME canonical four-step ancestry and every complete forward join.
This is not a claim that the family occurs or is entirely excluded.
The accepted seven-six growing-predecessor theorem is used directly.
-/
namespace P196.Actual196NongrowthAdjacency.FiveEightFiveFourEightIncoming
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open SevenColumn (NoOverflow OverflowTail)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

macro "fiveEightAccepted[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.FiveNineUpperSmallIncomingProfile
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (supplier ++ n.getId))).raw⟩

/-- Complete SAME growing step, including the entire forward join and finite tail. -/
def SameGrowingFourStep
    (k W : Nat) (d p : Nat → Nat) (L : Nat) (current source : List Nat) : Prop :=
  Canonical (orbit 196 (k-1)) p L ∧ Admissible L (columnSum p L) ∧
    4≤L ∧ L+1=W ∧ nextWidth (columnSum p L) L=W ∧
    (∀ i, i<W → nextColumns (columnSum p L) L i=columnSum d W i) ∧
    carry (columnSum p L) L=1 ∧
    wordPrefix (columnSum d W) 4=current ∧
    wordPrefix (columnSum p L) 4=source ∧
    OverflowTail (current.drop 1) (segment (columnSum p L) 1 3) (source.getD 0 0) 1 1

/-- The five actual lower and reflected upper carry positions of one row. -/
def CarryPorts (q : Nat → Nat) (L : Nat) (low high : List Nat) : Prop :=
  [carry q 0,carry q 1,carry q 2,carry q 3,carry q 4]=low ∧
    [carry q L,carry q (L-1),carry q (L-2),carry q (L-3),carry q (L-4)]=high

private theorem previous_four_candidates
    (k W a b c e : Nat) (d : Nat → Nat) (hW : 5≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4=[a,b,c,e]) :
    ∃ p L, Canonical (orbit 196 (k-1)) p L ∧
      Admissible L (columnSum p L) ∧ 4≤L ∧ W≤L+1 ∧
      nextWidth (columnSum p L) L=W ∧
      (∀ i, i<W → nextColumns (columnSum p L) L i=columnSum d W i) ∧
      wordPrefix (columnSum p L) 4 ∈ SevenColumn.prefixPredecessors [a,b,c,e] := by
  have positive := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    k W d (by omega) hcanon
  obtain ⟨p,L,can,ad,room,width,join⟩ :=
    fiveEightAccepted[actual_predecessor] k W d positive hcanon hW
  let q := columnSum p L
  have maxWidth : nextWidth q L≤L+1 := by
    unfold nextWidth
    split <;> omega
  have image := (Actual196FourteenSourceEighteenZeroReturn.image_four
    q L W d (by omega) join).trans hprefix
  have member := actual_mem_prefixPredecessors q L 4 ad (by decide) room
  rw [image] at member
  exact ⟨p,L,can,ad,room,by omega,width,join,member⟩

private theorem first_three_of_four
    (q : Nat → Nat) (a b c e : Nat)
    (h : wordPrefix q 4=[a,b,c,e]) :
    wordPrefix q 3=[a,b,c] := by
  have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) h
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) h
  have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) h
  change q 0=a at h0
  change q 1=b at h1
  change q 2=c at h2
  rw [Actual196FourteenSourceEighteenZeroReturn.prefix_three,h0,h1,h2]

private theorem four_entries
    (q : Nat → Nat) (a b c e : Nat)
    (h : wordPrefix q 4=[a,b,c,e]) :
    q 0=a ∧ q 1=b ∧ q 2=c ∧ q 3=e := by
  exact ⟨congrArg (fun xs : List Nat => xs.getD 0 0) h,
    congrArg (fun xs : List Nat => xs.getD 1 0) h,
    congrArg (fun xs : List Nat => xs.getD 2 0) h,
    congrArg (fun xs : List Nat => xs.getD 3 0) h⟩

private theorem small_head_flat
    (q : Nat → Nat) (L : Nat) (ad : Admissible L q) (room : 1≤L)
    (head : q 0≤8) : carry q L=0 := by
  have bit := carry_bounded q L ad.2.2.1 (L-1) (Nat.sub_le L 1)
  have high := fiveEightAccepted[high_transition] q L 0 ad (by omega)
  have eq : carry q L=(q 0+carry q (L-1))/10 := by
    simpa only [Nat.sub_zero,Nat.zero_add] using high
  omega

private theorem large_head_grows
    (q : Nat → Nat) (L : Nat) (ad : Admissible L q) (room : 1≤L)
    (head : 10≤q 0) : carry q L=1 := by
  have bit := carry_bounded q L ad.2.2.1 L (Nat.le_refl L)
  have high := fiveEightAccepted[high_transition] q L 0 ad (by omega)
  have eq : carry q L=(q 0+carry q (L-1))/10 := by
    simpa only [Nat.sub_zero,Nat.zero_add] using high
  omega

private theorem flat_step_of_prefix
    (k W L a b c e x y z v : Nat) (d p : Nat → Nat)
    (can : Canonical (orbit 196 (k-1)) p L)
    (ad : Admissible L (columnSum p L)) (room : 4≤L) (hW : 4≤W)
    (width : nextWidth (columnSum p L) L=W)
    (join : ∀ i, i<W → nextColumns (columnSum p L) L i=columnSum d W i)
    (current : wordPrefix (columnSum d W) 4=[a,b,c,e])
    (word : wordPrefix (columnSum p L) 4=[x,y,z,v]) (hx : x≤8) :
    Actual196FourteenSourceEighteenZeroReturn.SameNongrowingFourStep
      k W d p L [a,b,c,e] [x,y,z,v] := by
  let q := columnSum p L
  have head := (four_entries q x y z v word).1
  have flat := small_head_flat q L ad (by omega) (by rw [head]; exact hx)
  have equalWidth : L=W := by simpa [nextWidth,flat] using width
  have image := (Actual196FourteenSourceEighteenZeroReturn.image_four
    q L W d hW join).trans current
  have relation := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
    q L 4 [a,b,c,e] ad room flat image
  exact ⟨can,equalWidth,width,join,flat,current,word,relation⟩

private theorem one_prefix_obstruction
    (k W a b c : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 k) d W)
    (word : wordPrefix (columnSum d W) 4=[1,a,b,c])
    (bad : 10<a ∨ (0<a ∧ b+2<a)) : False := by
  obtain ⟨head,second,third,_fourth⟩ := four_entries (columnSum d W) 1 a b c word
  have tail := P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal.actual196_outer_one_tail
    k d W can head
  have upper := tail.1
  rcases bad with large | ⟨positive,small⟩
  · omega
  · have bound := (tail.2.2.2 (by omega)).1
    omega

private theorem bit_cases (r : Nat) (hr : r<2) : r=0 ∨ r=1 := by omega

private theorem inverse_two_fourteen_two (r : Nat) (hr : r<2) :
    SevenColumn.prefixPredecessors [2,14,2,2+2*r]=[[1,7,1,1+r]] := by
  rcases bit_cases r hr with rfl | rfl <;> decide

private theorem inverse_fourteen_twelve (r b c : Nat)
    (hr : r<2) (hb : b<2) (hc : c<2) :
    SevenColumn.prefixPredecessors [14,12,2+9*b,2+4*r+9*c]=
      [[7,6,1+4*b,1+2*r+4*c+10*b]] := by
  rcases bit_cases r hr with rfl | rfl <;>
    rcases bit_cases b hb with rfl | rfl <;>
    rcases bit_cases c hc with rfl | rfl <;> decide

private theorem inverse_fourteen_three_two (r c : Nat) (hr : r<2) (hc : c<2) :
    SevenColumn.prefixPredecessors [14,3,2,2+4*r+9*c]=[[7,1,11,2*r+5*c]] := by
  rcases bit_cases r hr with rfl | rfl <;>
    rcases bit_cases c hc with rfl | rfl <;> decide

private theorem inverse_seven_one_eleven (v : Nat) (hv : v≤7) :
    SevenColumn.prefixPredecessors [7,1,11,v]=
      (if v=0 then [] else [[3,10,15,(v-1)/2]]) := by
  have checked : ∀ i : Fin 8, SevenColumn.prefixPredecessors [7,1,11,i.val]=
      (if i.val=0 then [] else [[3,10,15,(i.val-1)/2]]) := by decide
  exact checked ⟨v,by omega⟩

private theorem inverse_three_ten_fifteen (v : Nat) (hv : v≤3) :
    SevenColumn.prefixPredecessors [3,10,15,v]=[[1,15,7,v/2]] := by
  have checked : ∀ i : Fin 4,
      SevenColumn.prefixPredecessors [3,10,15,i.val]=[[1,15,7,i.val/2]] := by decide
  exact checked ⟨v,by omega⟩

private theorem inverse_seven_six_three (b : Nat) (hb : b<2) :
    SevenColumn.prefixPredecessors [7,6,1+4*b]=[[3,13,2*b]] := by
  rcases bit_cases b hb with rfl | rfl <;> decide

private theorem inverse_fourteen_three_eleven (r c : Nat) (hr : r<2) (hc : c<2) :
    SevenColumn.prefixPredecessors [14,3,11,2+4*r+9*c]=
      [[7,1,15,10+2*r+5*c]] := by
  rcases bit_cases r hr with rfl | rfl <;>
    rcases bit_cases c hc with rfl | rfl <;> decide

private theorem inverse_seven_one_fifteen (r c : Nat) (hr : r<2) (hc : c<2) :
    SevenColumn.prefixPredecessors [7,1,15,10+2*r+5*c]=
      [[3,10,17,4+r+3*c]] := by
  rcases bit_cases r hr with rfl | rfl <;>
    rcases bit_cases c hc with rfl | rfl <;> decide

private theorem inverse_three_ten_seventeen (r c : Nat) (hr : r<2) (hc : c<2) :
    SevenColumn.prefixPredecessors [3,10,17,4+r+3*c]=
      [[1,15,8,(4+r+3*c)/2],[12,7,9,14+r+3*c]] := by
  rcases bit_cases r hr with rfl | rfl <;>
    rcases bit_cases c hc with rfl | rfl <;> decide

private theorem two_fourteen_two_impossible
    (k W r : Nat) (d : Nat → Nat) (hW : 5≤W) (hr : r<2)
    (can : Canonical (orbit 196 k) d W)
    (word : wordPrefix (columnSum d W) 4=[2,14,2,2+2*r]) : False := by
  obtain ⟨p,L,hp,_ad,_room,_bound,_width,_join,member⟩ :=
    previous_four_candidates k W 2 14 2 (2+2*r) d hW can word
  rw [inverse_two_fourteen_two r hr] at member
  have source : wordPrefix (columnSum p L) 4=[1,7,1,1+r] := by simpa using member
  exact one_prefix_obstruction (k-1) L 7 1 (1+r) p hp source
    (Or.inr ⟨by decide,by decide⟩)

private theorem three_ten_fifteen_small_impossible
    (k W v : Nat) (d : Nat → Nat) (hW : 5≤W) (hv : v≤3)
    (can : Canonical (orbit 196 k) d W)
    (word : wordPrefix (columnSum d W) 4=[3,10,15,v]) : False := by
  obtain ⟨p,L,hp,_ad,_room,_bound,_width,_join,member⟩ :=
    previous_four_candidates k W 3 10 15 v d hW can word
  rw [inverse_three_ten_fifteen v hv] at member
  have source : wordPrefix (columnSum p L) 4=[1,15,7,v/2] := by simpa using member
  exact one_prefix_obstruction (k-1) L 15 7 (v/2) p hp source
    (Or.inl (by decide))

private theorem seven_one_eleven_small_impossible
    (k W v : Nat) (d : Nat → Nat) (hW : 5≤W) (hv : v≤7)
    (can : Canonical (orbit 196 k) d W)
    (word : wordPrefix (columnSum d W) 4=[7,1,11,v]) : False := by
  obtain ⟨p,L,hp,ad,room,_bound,width,join,member⟩ :=
    previous_four_candidates k W 7 1 11 v d hW can word
  rw [inverse_seven_one_eleven v hv] at member
  by_cases zero : v=0
  · simp [zero] at member
  · have source : wordPrefix (columnSum p L) 4=[3,10,15,(v-1)/2] := by
      simpa [zero] using member
    have step := flat_step_of_prefix k W L 7 1 11 v 3 10 15 ((v-1)/2)
      d p hp ad room (by omega) width join word source (by decide)
    have equalWidth : L=W := step.2.1
    exact three_ten_fifteen_small_impossible (k-1) L ((v-1)/2) p
      (by omega) (by omega) hp source

private theorem seven_six_low_impossible
    (k W b v : Nat) (d : Nat → Nat) (hW : 5≤W) (hb : b<2)
    (can : Canonical (orbit 196 k) d W)
    (word : wordPrefix (columnSum d W) 4=[7,6,1+4*b,v]) : False := by
  obtain ⟨p,L,hp,_width,join,_growing,equalWidth,head,_tail⟩ :=
    Actual196TwoFourteenPZeroAOne.actual_seven_six_growing_predecessor
      k W (1+4*b) v d hW can word
  let q := columnSum p L
  have ad : Admissible L q := canonical_admissible _ _ _ hp
  have room : 4≤L := by omega
  have image4 := (Actual196FourteenSourceEighteenZeroReturn.image_four
    q L W d (by omega) join).trans word
  have image3 := first_three_of_four (nextColumns q L) 7 6 (1+4*b) v image4
  have member := actual_mem_prefixPredecessors q L 3 ad (by decide) (by omega)
  rw [image3,inverse_seven_six_three b hb] at member
  have source : wordPrefix q 3=[3,13,2*b] := by simpa using member
  have three := congrArg (fun xs : List Nat => xs.getD 0 0) source
  change q 0=3 at three
  change q 0=16 at head
  omega

private theorem fourteen_twelve_low_impossible
    (k W r b c : Nat) (d : Nat → Nat) (hW : 6≤W)
    (hr : r<2) (hb : b<2) (hc : c<2)
    (can : Canonical (orbit 196 k) d W)
    (word : wordPrefix (columnSum d W) 4=[14,12,2+9*b,2+4*r+9*c]) : False := by
  obtain ⟨p,L,hp,ad,room,_bound,width,join,member⟩ :=
    previous_four_candidates k W 14 12 (2+9*b) (2+4*r+9*c) d (by omega) can word
  rw [inverse_fourteen_twelve r b c hr hb hc] at member
  have source : wordPrefix (columnSum p L) 4=[7,6,1+4*b,1+2*r+4*c+10*b] := by
    simpa using member
  have step := flat_step_of_prefix k W L 14 12 (2+9*b) (2+4*r+9*c)
    7 6 (1+4*b) (1+2*r+4*c+10*b) d p hp ad room (by omega)
    width join word source (by decide)
  have equalWidth : L=W := step.2.1
  exact seven_six_low_impossible (k-1) L b (1+2*r+4*c+10*b) p
    (by omega) hb hp source

private theorem fourteen_three_two_impossible
    (k W r c : Nat) (d : Nat → Nat) (hW : 6≤W)
    (hr : r<2) (hc : c<2)
    (can : Canonical (orbit 196 k) d W)
    (word : wordPrefix (columnSum d W) 4=[14,3,2,2+4*r+9*c]) : False := by
  obtain ⟨p,L,hp,ad,room,_bound,width,join,member⟩ :=
    previous_four_candidates k W 14 3 2 (2+4*r+9*c) d (by omega) can word
  rw [inverse_fourteen_three_two r c hr hc] at member
  have source : wordPrefix (columnSum p L) 4=[7,1,11,2*r+5*c] := by
    simpa using member
  have step := flat_step_of_prefix k W L 14 3 2 (2+4*r+9*c)
    7 1 11 (2*r+5*c) d p hp ad room (by omega) width join word source (by decide)
  have equalWidth : L=W := step.2.1
  exact seven_one_eleven_small_impossible (k-1) L (2*r+5*c) p
    (by omega) (by omega) hp source

private theorem five_eight_five_candidates
    (r : Nat) (hr : r<2) (s : List Nat)
    (member : s ∈ SevenColumn.prefixPredecessors [5,8,5,4+4*r]) :
    s=[2,14,2,2+2*r] ∨
      ∃ a b c : Nat, a<2 ∧ b<2 ∧ c<2 ∧
        s=[14,3+9*a,2+9*b,2+4*r+9*c] := by
  rcases bit_cases r hr with rfl | rfl
  · have computed : SevenColumn.prefixPredecessors [5,8,5,4+4*0]=
        [[2,14,2,2],[14,3,2,2],[14,3,2,11],[14,3,11,2],[14,3,11,11],[14,12,2,2],[14,12,2,11],[14,12,11,2],[14,12,11,11]] := by decide
    have choices : s=[2,14,2,2] ∨ s=[14,3,2,2] ∨ s=[14,3,2,11] ∨ s=[14,3,11,2] ∨ s=[14,3,11,11] ∨ s=[14,12,2,2] ∨ s=[14,12,2,11] ∨ s=[14,12,11,2] ∨ s=[14,12,11,11] := by
      simpa [computed] using member
    rcases choices with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
    · exact Or.inl (by simpa using h0)
    · exact Or.inr ⟨0,0,0,by decide,by decide,by decide,by simpa using h1⟩
    · exact Or.inr ⟨0,0,1,by decide,by decide,by decide,by simpa using h2⟩
    · exact Or.inr ⟨0,1,0,by decide,by decide,by decide,by simpa using h3⟩
    · exact Or.inr ⟨0,1,1,by decide,by decide,by decide,by simpa using h4⟩
    · exact Or.inr ⟨1,0,0,by decide,by decide,by decide,by simpa using h5⟩
    · exact Or.inr ⟨1,0,1,by decide,by decide,by decide,by simpa using h6⟩
    · exact Or.inr ⟨1,1,0,by decide,by decide,by decide,by simpa using h7⟩
    · exact Or.inr ⟨1,1,1,by decide,by decide,by decide,by simpa using h8⟩
  · have computed : SevenColumn.prefixPredecessors [5,8,5,4+4*1]=
        [[2,14,2,4],[14,3,2,6],[14,3,2,15],[14,3,11,6],[14,3,11,15],[14,12,2,6],[14,12,2,15],[14,12,11,6],[14,12,11,15]] := by decide
    have choices : s=[2,14,2,4] ∨ s=[14,3,2,6] ∨ s=[14,3,2,15] ∨ s=[14,3,11,6] ∨ s=[14,3,11,15] ∨ s=[14,12,2,6] ∨ s=[14,12,2,15] ∨ s=[14,12,11,6] ∨ s=[14,12,11,15] := by
      simpa [computed] using member
    rcases choices with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
    · exact Or.inl (by simpa using h0)
    · exact Or.inr ⟨0,0,0,by decide,by decide,by decide,by simpa using h1⟩
    · exact Or.inr ⟨0,0,1,by decide,by decide,by decide,by simpa using h2⟩
    · exact Or.inr ⟨0,1,0,by decide,by decide,by decide,by simpa using h3⟩
    · exact Or.inr ⟨0,1,1,by decide,by decide,by decide,by simpa using h4⟩
    · exact Or.inr ⟨1,0,0,by decide,by decide,by decide,by simpa using h5⟩
    · exact Or.inr ⟨1,0,1,by decide,by decide,by decide,by simpa using h6⟩
    · exact Or.inr ⟨1,1,0,by decide,by decide,by decide,by simpa using h7⟩
    · exact Or.inr ⟨1,1,1,by decide,by decide,by decide,by simpa using h8⟩

private theorem five_eight_five_growing_source
    (k W r : Nat) (d : Nat → Nat) (hW : 7≤W) (hr : r<2)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4=[5,8,5,4+4*r]) :
    ∃ p L c, c<2 ∧ SameGrowingFourStep k W d p L
      [5,8,5,4+4*r] [14,3,11,2+4*r+9*c] := by
  obtain ⟨p,L,can,ad,room,bound,width,join,member⟩ :=
    previous_four_candidates k W 5 8 5 (4+4*r) d (by omega) hcanon hprefix
  let q := columnSum p L
  have sourceRoom : 6≤L := by omega
  obtain ⟨c,cbit,word⟩ :
      ∃ c : Nat, c<2 ∧ wordPrefix q 4=[14,3,11,2+4*r+9*c] := by
    rcases five_eight_five_candidates r hr (wordPrefix q 4) member with flat | ⟨a,b,c,abit,bbit,cbit,word⟩
    · exact False.elim (two_fourteen_two_impossible (k-1) L r p (by omega) hr can flat)
    · have azero : a=0 := by
        rcases bit_cases a abit with zero | one
        · exact zero
        · exact False.elim (fourteen_twelve_low_impossible (k-1) L r b c p sourceRoom
            hr bbit cbit can (by simpa only [one,Nat.reduceMul,Nat.reduceAdd] using word))
      have bone : b=1 := by
        rcases bit_cases b bbit with zero | one
        · exact False.elim (fourteen_three_two_impossible (k-1) L r c p sourceRoom
            hr cbit can (by simpa only [azero,zero,Nat.reduceMul,Nat.reduceAdd,Nat.add_zero] using word))
        · exact one
      exact ⟨c,cbit,by simpa only [azero,bone,Nat.reduceMul,Nat.reduceAdd,Nat.add_zero] using word⟩
  have head := (four_entries q 14 3 11 (2+4*r+9*c) word).1
  have growing := large_head_grows q L ad (by omega) (by omega)
  have growWidth : L+1=W := by simpa [nextWidth,growing] using width
  have image := (Actual196FourteenSourceEighteenZeroReturn.image_four
    q L W d (by omega) join).trans hprefix
  have tail := (Actual196FourteenSourceEighteenZeroReturn.growing_four_frame
    5 8 5 (4+4*r) (by decide) (by decide) q L ad room growing image).2
  exact ⟨p,L,c,cbit,can,ad,room,growWidth,width,join,growing,hprefix,word,tail⟩

private theorem fourteen_three_eleven_nongrowing
    (k W r c : Nat) (d : Nat → Nat) (hW : 5≤W) (hr : r<2) (hc : c<2)
    (can : Canonical (orbit 196 k) d W)
    (word : wordPrefix (columnSum d W) 4=[14,3,11,2+4*r+9*c]) :
    ∃ p L, Actual196FourteenSourceEighteenZeroReturn.SameNongrowingFourStep
      k W d p L [14,3,11,2+4*r+9*c] [7,1,15,10+2*r+5*c] := by
  obtain ⟨p,L,hp,ad,room,_bound,width,join,member⟩ :=
    previous_four_candidates k W 14 3 11 (2+4*r+9*c) d hW can word
  rw [inverse_fourteen_three_eleven r c hr hc] at member
  have source : wordPrefix (columnSum p L) 4=[7,1,15,10+2*r+5*c] := by
    simpa using member
  exact ⟨p,L,flat_step_of_prefix k W L 14 3 11 (2+4*r+9*c)
    7 1 15 (10+2*r+5*c) d p hp ad room (by omega) width join word source (by decide)⟩

private theorem seven_one_fifteen_nongrowing
    (k W r c : Nat) (d : Nat → Nat) (hW : 5≤W) (hr : r<2) (hc : c<2)
    (can : Canonical (orbit 196 k) d W)
    (word : wordPrefix (columnSum d W) 4=[7,1,15,10+2*r+5*c]) :
    ∃ p L, Actual196FourteenSourceEighteenZeroReturn.SameNongrowingFourStep
      k W d p L [7,1,15,10+2*r+5*c] [3,10,17,4+r+3*c] := by
  obtain ⟨p,L,hp,ad,room,_bound,width,join,member⟩ :=
    previous_four_candidates k W 7 1 15 (10+2*r+5*c) d hW can word
  rw [inverse_seven_one_fifteen r c hr hc] at member
  have source : wordPrefix (columnSum p L) 4=[3,10,17,4+r+3*c] := by simpa using member
  exact ⟨p,L,flat_step_of_prefix k W L 7 1 15 (10+2*r+5*c)
    3 10 17 (4+r+3*c) d p hp ad room (by omega) width join word source (by decide)⟩

private theorem three_ten_seventeen_growing
    (k W r c : Nat) (d : Nat → Nat) (hW : 6≤W) (hr : r<2) (hc : c<2)
    (can : Canonical (orbit 196 k) d W)
    (word : wordPrefix (columnSum d W) 4=[3,10,17,4+r+3*c]) :
    ∃ p L, SameGrowingFourStep k W d p L
      [3,10,17,4+r+3*c] [12,7,9,14+r+3*c] := by
  obtain ⟨p,L,hp,ad,room,_bound,width,join,member⟩ :=
    previous_four_candidates k W 3 10 17 (4+r+3*c) d (by omega) can word
  let q := columnSum p L
  rw [inverse_three_ten_seventeen r c hr hc] at member
  have choices : wordPrefix q 4=[1,15,8,(4+r+3*c)/2] ∨
      wordPrefix q 4=[12,7,9,14+r+3*c] := by simpa using member
  have source : wordPrefix q 4=[12,7,9,14+r+3*c] := by
    rcases choices with flat | grows
    · exact False.elim (one_prefix_obstruction (k-1) L 15 8 ((4+r+3*c)/2) p hp
        flat (Or.inl (by decide)))
    · exact grows
  have head := (four_entries q 12 7 9 (14+r+3*c) source).1
  have growing := large_head_grows q L ad (by omega) (by omega)
  have growWidth : L+1=W := by simpa [nextWidth,growing] using width
  have image := (Actual196FourteenSourceEighteenZeroReturn.image_four
    q L W d (by omega) join).trans word
  have tail := (Actual196FourteenSourceEighteenZeroReturn.growing_four_frame
    3 10 17 (4+r+3*c) (by decide) (by decide) q L ad room growing image).2
  exact ⟨p,L,hp,ad,room,growWidth,width,join,growing,word,source,tail⟩

private theorem fourth_low_values (r c : Nat) (hr : r<2) (hc : c<2) :
    (2+4*r+9*c+1)/10=c ∧
    (10+2*r+5*c+1)/10=1 ∧
    (4+r+3*c+1)/10=0 ∧
    (14+r+3*c)/10=1 := by
  rcases bit_cases r hr with rfl | rfl <;>
    rcases bit_cases c hc with rfl | rfl <;> decide

private theorem fourteen_high_scalar
    (r c e u v w : Nat) (hr : r<2) (hc : c<2)
    (he : e≤1) (_hu : u≤1) (hv : v≤1) (hw : w≤1)
    (h1 : u=(3+v)/10)
    (h2 : v=(11+w)/10)
    (h3 : w=(2+4*r+9*c+e)/10) : u=0 ∧ v=1 ∧ w=c := by
  rcases bit_cases r hr with rfl | rfl <;>
    rcases bit_cases c hc with rfl | rfl <;> omega

private theorem seven_high_scalar
    (r c e u v w : Nat) (hr : r<2) (hc : c<2)
    (he : e≤1) (_hu : u≤1) (hv : v≤1) (hw : w≤1)
    (h1 : u=(1+v)/10)
    (h2 : v=(15+w)/10)
    (h3 : w=(10+2*r+5*c+e)/10) : u=0 ∧ v=1 ∧ w=1 := by
  rcases bit_cases r hr with rfl | rfl <;>
    rcases bit_cases c hc with rfl | rfl <;> omega

private theorem three_high_scalar
    (r c e u v w : Nat) (hr : r<2) (hc : c<2)
    (he : e≤1) (_hu : u≤1) (hv : v≤1) (hw : w≤1)
    (h1 : u=(10+v)/10)
    (h2 : v=(17+w)/10)
    (h3 : w=(4+r+3*c+e)/10) : u=1 ∧ v=1 ∧ w=0 := by
  rcases bit_cases r hr with rfl | rfl <;>
    rcases bit_cases c hc with rfl | rfl <;> omega

private theorem twelve_high_scalar
    (r c e u v w : Nat) (hr : r<2) (hc : c<2)
    (he : e≤1) (_hu : u≤1) (hv : v≤1) (hw : w≤1)
    (h1 : u=(7+v)/10)
    (h2 : v=(9+w)/10)
    (h3 : w=(14+r+3*c+e)/10) : u=0 ∧ v=1 ∧ w=1 := by
  rcases bit_cases r hr with rfl | rfl <;>
    rcases bit_cases c hc with rfl | rfl <;> omega

private theorem fourteen_physical_ports
    (q : Nat → Nat) (L r c : Nat) (ad : Admissible L q) (room : 4≤L)
    (hr : r<2) (hc : c<2)
    (word : wordPrefix q 4=[14,3,11,2+4*r+9*c])
    (mode : carry q L=1) :
    ∃ e : Nat, e<2 ∧ CarryPorts q L [0,1,0,1,c] [1,0,1,c,e] := by
  obtain ⟨head,second,third,fourth⟩ := four_entries q 14 3 11 (2+4*r+9*c) word
  have low1 : carry q 1=1 := by
    change (q 0+0)/10=1
    rw [head]
  have low2 : carry q 2=0 := by
    change (q 1+carry q 1)/10=0
    rw [second,low1]
  have low3 : carry q 3=1 := by
    change (q 2+carry q 2)/10=1
    rw [third,low2]
  have low4 : carry q 4=c := by
    change (q 3+carry q 3)/10=c
    rw [fourth,low3]
    exact (fourth_low_values r c hr hc).1
  let e := carry q (L-4)
  let u := carry q (L-1)
  let v := carry q (L-2)
  let w := carry q (L-3)
  have ebit : e≤1 := carry_bounded q L ad.2.2.1 (L-4) (Nat.sub_le L 4)
  have ubit : u≤1 := carry_bounded q L ad.2.2.1 (L-1) (Nat.sub_le L 1)
  have vbit : v≤1 := carry_bounded q L ad.2.2.1 (L-2) (Nat.sub_le L 2)
  have wbit : w≤1 := carry_bounded q L ad.2.2.1 (L-3) (Nat.sub_le L 3)
  have h1 := fiveEightAccepted[high_transition] q L 1 ad (by omega)
  have h2 := fiveEightAccepted[high_transition] q L 2 ad (by omega)
  have h3 := fiveEightAccepted[high_transition] q L 3 ad (by omega)
  change u=(q 1+v)/10 at h1
  change v=(q 2+w)/10 at h2
  change w=(q 3+e)/10 at h3
  rw [second] at h1
  rw [third] at h2
  rw [fourth] at h3
  obtain ⟨high1,high2,high3⟩ :=
    fourteen_high_scalar r c e u v w hr hc ebit ubit vbit wbit h1 h2 h3
  have lows : [carry q 0,carry q 1,carry q 2,carry q 3,carry q 4]=[0,1,0,1,c] := by
    simp only [show carry q 0=0 from rfl,low1,low2,low3,low4]
  have highs : [carry q L,carry q (L-1),carry q (L-2),carry q (L-3),carry q (L-4)]=[1,0,1,c,e] := by
    change [carry q L,u,v,w,e]=[1,0,1,c,e]
    rw [mode,high1,high2,high3]
  exact ⟨e,by omega,lows,highs⟩

private theorem seven_physical_ports
    (q : Nat → Nat) (L r c : Nat) (ad : Admissible L q) (room : 4≤L)
    (hr : r<2) (hc : c<2)
    (word : wordPrefix q 4=[7,1,15,10+2*r+5*c])
    (mode : carry q L=0)
    (emitted : nextColumns q L 3=2+4*r+9*c) :
    CarryPorts q L [0,0,0,1,1] [0,0,1,1,1-c] := by
  obtain ⟨head,second,third,fourth⟩ := four_entries q 7 1 15 (10+2*r+5*c) word
  have low1 : carry q 1=0 := by
    change (q 0+0)/10=0
    rw [head]
  have low2 : carry q 2=0 := by
    change (q 1+carry q 1)/10=0
    rw [second,low1]
  have low3 : carry q 3=1 := by
    change (q 2+carry q 2)/10=1
    rw [third,low2]
  have low4 : carry q 4=1 := by
    change (q 3+carry q 3)/10=1
    rw [fourth,low3]
    exact (fourth_low_values r c hr hc).2.1
  let e := carry q (L-4)
  let u := carry q (L-1)
  let v := carry q (L-2)
  let w := carry q (L-3)
  have ebit : e≤1 := carry_bounded q L ad.2.2.1 (L-4) (Nat.sub_le L 4)
  have ubit : u≤1 := carry_bounded q L ad.2.2.1 (L-1) (Nat.sub_le L 1)
  have vbit : v≤1 := carry_bounded q L ad.2.2.1 (L-2) (Nat.sub_le L 2)
  have wbit : w≤1 := carry_bounded q L ad.2.2.1 (L-3) (Nat.sub_le L 3)
  have h1 := fiveEightAccepted[high_transition] q L 1 ad (by omega)
  have h2 := fiveEightAccepted[high_transition] q L 2 ad (by omega)
  have h3 := fiveEightAccepted[high_transition] q L 3 ad (by omega)
  change u=(q 1+v)/10 at h1
  change v=(q 2+w)/10 at h2
  change w=(q 3+e)/10 at h3
  rw [second] at h1
  rw [third] at h2
  rw [fourth] at h3
  obtain ⟨high1,high2,high3⟩ :=
    seven_high_scalar r c e u v w hr hc ebit ubit vbit wbit h1 h2 h3
  have high3actual : carry q (L-3)=1 := high3
  have cell := fiveEightAccepted[ng_cell] q L 3 1 1 (2+4*r+9*c)
    ad (by omega) mode low3 high3actual emitted
  have equation :
      (2+4*r+9*c)+10*(carry q 4+1)=2*q 3+1+carry q (L-4) :=
    cell.2.2.2.2.2
  rw [low4,fourth] at equation
  have high4 : e=1-c := by change carry q (L-4)=1-c; omega
  have lows : [carry q 0,carry q 1,carry q 2,carry q 3,carry q 4]=[0,0,0,1,1] := by
    simp only [show carry q 0=0 from rfl,low1,low2,low3,low4]
  have highs : [carry q L,carry q (L-1),carry q (L-2),carry q (L-3),carry q (L-4)]=[0,0,1,1,1-c] := by
    change [carry q L,u,v,w,e]=[0,0,1,1,1-c]
    rw [mode,high1,high2,high3,high4]
  exact ⟨lows,highs⟩

private theorem three_physical_ports
    (q : Nat → Nat) (L r c : Nat) (ad : Admissible L q) (room : 4≤L)
    (hr : r<2) (hc : c<2)
    (word : wordPrefix q 4=[3,10,17,4+r+3*c])
    (mode : carry q L=0)
    (emitted : nextColumns q L 3=10+2*r+5*c) :
    CarryPorts q L [0,0,1,1,0] [0,1,1,0,1-c] := by
  obtain ⟨head,second,third,fourth⟩ := four_entries q 3 10 17 (4+r+3*c) word
  have low1 : carry q 1=0 := by
    change (q 0+0)/10=0
    rw [head]
  have low2 : carry q 2=1 := by
    change (q 1+carry q 1)/10=1
    rw [second,low1]
  have low3 : carry q 3=1 := by
    change (q 2+carry q 2)/10=1
    rw [third,low2]
  have low4 : carry q 4=0 := by
    change (q 3+carry q 3)/10=0
    rw [fourth,low3]
    exact (fourth_low_values r c hr hc).2.2.1
  let e := carry q (L-4)
  let u := carry q (L-1)
  let v := carry q (L-2)
  let w := carry q (L-3)
  have ebit : e≤1 := carry_bounded q L ad.2.2.1 (L-4) (Nat.sub_le L 4)
  have ubit : u≤1 := carry_bounded q L ad.2.2.1 (L-1) (Nat.sub_le L 1)
  have vbit : v≤1 := carry_bounded q L ad.2.2.1 (L-2) (Nat.sub_le L 2)
  have wbit : w≤1 := carry_bounded q L ad.2.2.1 (L-3) (Nat.sub_le L 3)
  have h1 := fiveEightAccepted[high_transition] q L 1 ad (by omega)
  have h2 := fiveEightAccepted[high_transition] q L 2 ad (by omega)
  have h3 := fiveEightAccepted[high_transition] q L 3 ad (by omega)
  change u=(q 1+v)/10 at h1
  change v=(q 2+w)/10 at h2
  change w=(q 3+e)/10 at h3
  rw [second] at h1
  rw [third] at h2
  rw [fourth] at h3
  obtain ⟨high1,high2,high3⟩ :=
    three_high_scalar r c e u v w hr hc ebit ubit vbit wbit h1 h2 h3
  have high3actual : carry q (L-3)=0 := high3
  have cell := fiveEightAccepted[ng_cell] q L 3 1 0 (10+2*r+5*c)
    ad (by omega) mode low3 high3actual emitted
  have equation :
      (10+2*r+5*c)+10*(carry q 4+0)=2*q 3+1+carry q (L-4) :=
    cell.2.2.2.2.2
  rw [low4,fourth] at equation
  have high4 : e=1-c := by change carry q (L-4)=1-c; omega
  have lows : [carry q 0,carry q 1,carry q 2,carry q 3,carry q 4]=[0,0,1,1,0] := by
    simp only [show carry q 0=0 from rfl,low1,low2,low3,low4]
  have highs : [carry q L,carry q (L-1),carry q (L-2),carry q (L-3),carry q (L-4)]=[0,1,1,0,1-c] := by
    change [carry q L,u,v,w,e]=[0,1,1,0,1-c]
    rw [mode,high1,high2,high3,high4]
  exact ⟨lows,highs⟩

private theorem twelve_physical_ports
    (q : Nat → Nat) (L r c : Nat) (ad : Admissible L q) (room : 4≤L)
    (hr : r<2) (hc : c<2)
    (word : wordPrefix q 4=[12,7,9,14+r+3*c])
    (mode : carry q L=1) :
    ∃ e : Nat, e<2 ∧ CarryPorts q L [0,1,0,0,1] [1,0,1,1,e] := by
  obtain ⟨head,second,third,fourth⟩ := four_entries q 12 7 9 (14+r+3*c) word
  have low1 : carry q 1=1 := by
    change (q 0+0)/10=1
    rw [head]
  have low2 : carry q 2=0 := by
    change (q 1+carry q 1)/10=0
    rw [second,low1]
  have low3 : carry q 3=0 := by
    change (q 2+carry q 2)/10=0
    rw [third,low2]
  have low4 : carry q 4=1 := by
    change (q 3+carry q 3)/10=1
    rw [fourth,low3]
    simpa only [Nat.add_zero] using (fourth_low_values r c hr hc).2.2.2
  let e := carry q (L-4)
  let u := carry q (L-1)
  let v := carry q (L-2)
  let w := carry q (L-3)
  have ebit : e≤1 := carry_bounded q L ad.2.2.1 (L-4) (Nat.sub_le L 4)
  have ubit : u≤1 := carry_bounded q L ad.2.2.1 (L-1) (Nat.sub_le L 1)
  have vbit : v≤1 := carry_bounded q L ad.2.2.1 (L-2) (Nat.sub_le L 2)
  have wbit : w≤1 := carry_bounded q L ad.2.2.1 (L-3) (Nat.sub_le L 3)
  have h1 := fiveEightAccepted[high_transition] q L 1 ad (by omega)
  have h2 := fiveEightAccepted[high_transition] q L 2 ad (by omega)
  have h3 := fiveEightAccepted[high_transition] q L 3 ad (by omega)
  change u=(q 1+v)/10 at h1
  change v=(q 2+w)/10 at h2
  change w=(q 3+e)/10 at h3
  rw [second] at h1
  rw [third] at h2
  rw [fourth] at h3
  obtain ⟨high1,high2,high3⟩ :=
    twelve_high_scalar r c e u v w hr hc ebit ubit vbit wbit h1 h2 h3
  have lows : [carry q 0,carry q 1,carry q 2,carry q 3,carry q 4]=[0,1,0,0,1] := by
    simp only [show carry q 0=0 from rfl,low1,low2,low3,low4]
  have highs : [carry q L,carry q (L-1),carry q (L-2),carry q (L-3),carry q (L-4)]=[1,0,1,1,e] := by
    change [carry q L,u,v,w,e]=[1,0,1,1,e]
    rw [mode,high1,high2,high3]
  exact ⟨e,by omega,lows,highs⟩

private theorem five_eight_five_width
    (k W r : Nat) (d : Nat → Nat) (hW : 4≤W)
    (can : Canonical (orbit 196 k) d W)
    (word : wordPrefix (columnSum d W) 4=[5,8,5,4+4*r]) : 7≤W := by
  have ad := canonical_admissible _ _ _ can
  obtain ⟨head,_second,third,fourth⟩ := four_entries (columnSum d W) 5 8 5 (4+4*r) word
  by_cases large : 7≤W
  · exact large
  · have small : W=4 ∨ W=5 ∨ W=6 := by omega
    rcases small with four | five | six
    · have mirror := ad.2.2.2.1 0 (by omega)
      rw [show W-1-0=3 by omega,head,fourth] at mirror
      omega
    · have parity := ad.2.2.2.2 2 (by omega) (by omega)
      rw [third] at parity
      exact False.elim ((by decide : ¬ (5 : Nat)%2=0) parity)
    · have mirror := ad.2.2.2.1 2 (by omega)
      rw [show W-1-2=3 by omega,third,fourth] at mirror
      omega

private theorem twelve_seven_nine_width
    (q : Nat → Nat) (K r c : Nat) (ad : Admissible K q) (room : 5≤K)
    (word : wordPrefix q 4=[12,7,9,14+r+3*c]) : 7≤K := by
  obtain ⟨_head,second,third,fourth⟩ := four_entries q 12 7 9 (14+r+3*c) word
  by_cases large : 7≤K
  · exact large
  · have small : K=5 ∨ K=6 := by omega
    rcases small with five | six
    · have mirror := ad.2.2.2.1 1 (by omega)
      rw [show K-1-1=3 by omega,second,fourth] at mirror
      omega
    · have mirror := ad.2.2.2.1 2 (by omega)
      rw [show K-1-2=3 by omega,third,fourth] at mirror
      omega

private theorem paired_middle_width_ne_eight
    (f g : Nat → Nat) (J H c : Nat) (same : H=J)
    (fp : CarryPorts f J [0,0,0,1,1] [0,0,1,1,1-c])
    (gp : CarryPorts g H [0,0,1,1,0] [0,1,1,0,1-c]) : J≠8 := by
  intro eight
  have flow := congrArg (fun xs : List Nat => xs.getD 4 0) fp.1
  have fhigh := congrArg (fun xs : List Nat => xs.getD 4 0) fp.2
  have glow := congrArg (fun xs : List Nat => xs.getD 4 0) gp.1
  have ghigh := congrArg (fun xs : List Nat => xs.getD 4 0) gp.2
  change carry f 4=1 at flow
  change carry f (J-4)=1-c at fhigh
  change carry g 4=0 at glow
  change carry g (H-4)=1-c at ghigh
  rw [show J-4=4 by omega,flow] at fhigh
  rw [show H-4=4 by omega,glow] at ghigh
  exact (by decide : ¬ (1 : Nat)=0) (fhigh.trans ghigh.symm)

/-- The four SAME incoming rows and both physical fourth-column bits are retained. -/
def FiveEightFiveFourEightHistory (k W r : Nat) (d : Nat → Nat) : Prop :=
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
            8≤K ∧ K+2=W ∧ 0<(((k-1)-1)-1)-1

theorem actual196_five_eight_five_four_eight_history
    (k W r : Nat) (d : Nat → Nat) (hW : 4≤W) (hr : r<2)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4=[5,8,5,4+4*r]) :
    FiveEightFiveFourEightHistory k W r d := by
  have wide := five_eight_five_width k W r d hW hcanon hprefix
  obtain ⟨p,L,c,cbit,first⟩ :=
    five_eight_five_growing_source k W r d wide hr hcanon hprefix
  have firstCopy := first
  obtain ⟨canP,adP,roomP,widthP,_nextP,_joinP,growsP,_currentP,wordP,_tailP⟩ := firstCopy
  have room6 : 6≤L := by omega
  obtain ⟨e,ebit,portsP⟩ :=
    fourteen_physical_ports (columnSum p L) L r c adP roomP hr cbit wordP growsP
  obtain ⟨f,J,second⟩ :=
    fourteen_three_eleven_nongrowing (k-1) L r c p (by omega) hr cbit canP wordP
  have secondCopy := second
  obtain ⟨canF,equalF,_nextF,joinF,flatF,_currentF,wordF,_relationF⟩ := secondCopy
  have adF := canonical_admissible _ _ _ canF
  have fourthP := (four_entries (columnSum p L) 14 3 11 (2+4*r+9*c) wordP).2.2.2
  have emittedF : nextColumns (columnSum f J) J 3=2+4*r+9*c :=
    (joinF 3 (by omega)).trans fourthP
  have portsF := seven_physical_ports (columnSum f J) J r c adF
    (by omega) hr cbit wordF flatF emittedF
  obtain ⟨g,H,third⟩ :=
    seven_one_fifteen_nongrowing ((k-1)-1) J r c f (by omega) hr cbit canF wordF
  have thirdCopy := third
  obtain ⟨canG,equalG,_nextG,joinG,flatG,_currentG,wordG,_relationG⟩ := thirdCopy
  have adG := canonical_admissible _ _ _ canG
  have fourthF := (four_entries (columnSum f J) 7 1 15 (10+2*r+5*c) wordF).2.2.2
  have emittedG : nextColumns (columnSum g H) H 3=10+2*r+5*c :=
    (joinG 3 (by omega)).trans fourthF
  have portsG := three_physical_ports (columnSum g H) H r c adG
    (by omega) hr cbit wordG flatG emittedG
  obtain ⟨h,K,last⟩ :=
    three_ten_seventeen_growing (((k-1)-1)-1) H r c g (by omega) hr cbit canG wordG
  have lastCopy := last
  obtain ⟨canH,adH,roomH,widthH,_nextH,_joinH,growsH,_currentH,wordH,_tailH⟩ := lastCopy
  obtain ⟨z,zbit,portsH⟩ :=
    twelve_physical_ports (columnSum h K) K r c adH roomH hr cbit wordH growsH
  have room7 := twelve_seven_nine_width (columnSum h K) K r c adH (by omega) wordH
  have widthDrop : K+2=W := by omega
  have positive := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    ((((k-1)-1)-1)-1) K h (by omega) canH
  have middleNotEight := paired_middle_width_ne_eight
    (columnSum f J) (columnSum g H) J H c equalG portsF portsG
  have oldestWide : 8≤K := by omega
  exact ⟨by omega,by omega,p,L,c,e,cbit,ebit,first,portsP,
    f,J,second,portsF,g,H,third,portsG,h,K,z,zbit,last,portsH,
    oldestWide,widthDrop,positive⟩

private theorem selected_ten_sixteen_arithmetic
    (v : Nat) (hv : v=8 ∨ v=9 ∨ v=17) :
    v/10<2 ∧ (4+4*(v/10))/10=0 ∧
      v=2*(4+4*(v/10))+v%2 := by
  rcases hv with rfl | rfl | rfl <;> decide

private theorem inverse_ten_sixteen_ten
    (v : Nat) (hv : v=8 ∨ v=9 ∨ v=17) :
    SevenColumn.prefixPredecessors [10,16,10,v]=
      [[5,8,5,4+4*(v/10)]] := by
  rcases hv with rfl | rfl | rfl <;> decide

private theorem five_high_scalar
    (r e u v w : Nat) (hr : r<2)
    (he : e≤1) (_hu : u≤1) (hv : v≤1) (hw : w≤1)
    (h1 : u=(8+v)/10) (h2 : v=(5+w)/10)
    (h3 : w=(4+4*r+e)/10) : u=0 ∧ v=0 ∧ w=0 := by
  rcases bit_cases r hr with rfl | rfl <;> omega

private theorem five_physical_ports
    (q : Nat → Nat) (L v : Nat) (ad : Admissible L q) (room : 4≤L)
    (hv : v=8 ∨ v=9 ∨ v=17)
    (word : wordPrefix q 4=[5,8,5,4+4*(v/10)])
    (mode : carry q L=0) (emitted : nextColumns q L 3=v) :
    CarryPorts q L [0,0,0,0,0] [0,0,0,0,v%2] := by
  have arithmetic := selected_ten_sixteen_arithmetic v hv
  obtain ⟨head,second,third,fourth⟩ :=
    four_entries q 5 8 5 (4+4*(v/10)) word
  have low1 : carry q 1=0 := by
    change (q 0+0)/10=0
    rw [head]
  have low2 : carry q 2=0 := by
    change (q 1+carry q 1)/10=0
    rw [second,low1]
  have low3 : carry q 3=0 := by
    change (q 2+carry q 2)/10=0
    rw [third,low2]
  have low4 : carry q 4=0 := by
    change (q 3+carry q 3)/10=0
    rw [fourth,low3,Nat.add_zero]
    exact arithmetic.2.1
  let e := carry q (L-4)
  let u := carry q (L-1)
  let s := carry q (L-2)
  let w := carry q (L-3)
  have ebit : e≤1 := carry_bounded q L ad.2.2.1 (L-4) (Nat.sub_le L 4)
  have ubit : u≤1 := carry_bounded q L ad.2.2.1 (L-1) (Nat.sub_le L 1)
  have sbit : s≤1 := carry_bounded q L ad.2.2.1 (L-2) (Nat.sub_le L 2)
  have wbit : w≤1 := carry_bounded q L ad.2.2.1 (L-3) (Nat.sub_le L 3)
  have h1 := fiveEightAccepted[high_transition] q L 1 ad (by omega)
  have h2 := fiveEightAccepted[high_transition] q L 2 ad (by omega)
  have h3 := fiveEightAccepted[high_transition] q L 3 ad (by omega)
  change u=(q 1+s)/10 at h1
  change s=(q 2+w)/10 at h2
  change w=(q 3+e)/10 at h3
  rw [second] at h1
  rw [third] at h2
  rw [fourth] at h3
  obtain ⟨high1,high2,high3⟩ :=
    five_high_scalar (v/10) e u s w arithmetic.1 ebit ubit sbit wbit h1 h2 h3
  have high3actual : carry q (L-3)=0 := high3
  have cell := fiveEightAccepted[ng_cell] q L 3 0 0 v
    ad (by omega) mode low3 high3actual emitted
  have equation : v+10*(carry q 4+0)=2*q 3+0+carry q (L-4) :=
    cell.2.2.2.2.2
  rw [low4,fourth] at equation
  have high4 : e=v%2 := by
    have value := arithmetic.2.2
    change carry q (L-4)=v%2
    omega
  have lows : [carry q 0,carry q 1,carry q 2,carry q 3,carry q 4]=[0,0,0,0,0] := by
    simp only [show carry q 0=0 from rfl,low1,low2,low3,low4]
  have highs : [carry q L,carry q (L-1),carry q (L-2),carry q (L-3),carry q (L-4)]=[0,0,0,0,v%2] := by
    change [carry q L,u,s,w,e]=[0,0,0,0,v%2]
    rw [mode,high1,high2,high3,high4]
  exact ⟨lows,highs⟩

/-- The original current row, its SAME nongrowing source, and the full four-step continuation. -/
def TenSixteenTenSelectedHistory (k W v : Nat) (d : Nat → Nat) : Prop :=
    6≤k ∧ 10≤W ∧
    ∃ (p : Nat → Nat) (L : Nat),
      Actual196FourteenSourceEighteenZeroReturn.SameNongrowingFourStep
        k W d p L [10,16,10,v] [5,8,5,4+4*(v/10)] ∧
      CarryPorts (columnSum p L) L [0,0,0,0,0] [0,0,0,0,v%2] ∧
      FiveEightFiveFourEightHistory (k-1) L (v/10) p

theorem actual196_ten_sixteen_ten_selected_history
    (k W v : Nat) (d : Nat → Nat) (hW : 4≤W)
    (hv : v=8 ∨ v=9 ∨ v=17)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4=[10,16,10,v]) :
    TenSixteenTenSelectedHistory k W v d := by
  have ad := canonical_admissible _ _ _ hcanon
  obtain ⟨head,_second,_third,fourth⟩ := four_entries (columnSum d W) 10 16 10 v hprefix
  have room : 5≤W := by
    by_cases large : 5≤W
    · exact large
    · have mirror := ad.2.2.2.1 0 (by omega)
      rw [show W-1-0=3 by omega,head,fourth] at mirror
      rcases hv with eight | nine | seventeen <;> omega
  obtain ⟨p,L,can,sourceAd,sourceRoom,_bound,width,join,member⟩ :=
    previous_four_candidates k W 10 16 10 v d room hcanon hprefix
  rw [inverse_ten_sixteen_ten v hv] at member
  have word : wordPrefix (columnSum p L) 4=[5,8,5,4+4*(v/10)] := by
    simpa using member
  have step := flat_step_of_prefix k W L 10 16 10 v 5 8 5 (4+4*(v/10))
    d p can sourceAd sourceRoom hW width join hprefix word (by decide)
  have equalWidth : L=W := step.2.1
  have mode : carry (columnSum p L) L=0 := step.2.2.2.2.1
  have emitted : nextColumns (columnSum p L) L 3=v := (join 3 (by omega)).trans fourth
  have ports := five_physical_ports (columnSum p L) L v sourceAd sourceRoom hv word mode emitted
  have earlier := actual196_five_eight_five_four_eight_history (k-1) L (v/10) p
    sourceRoom (selected_ten_sixteen_arithmetic v hv).1 can word
  have clock : 5≤k-1 := earlier.1
  have wide : 10≤L := earlier.2.1
  exact ⟨by omega,by omega,p,L,step,ports,earlier⟩

#print axioms actual196_five_eight_five_four_eight_history
#print axioms actual196_ten_sixteen_ten_selected_history

end P196.Actual196NongrowthAdjacency.FiveEightFiveFourEightIncoming
