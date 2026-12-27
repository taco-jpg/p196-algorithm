import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneSixteen
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneNineOpeningRows

/-! The actual t16 phase48 preimage excludes the phase45 fourth10/15
rows through complete phase46 suffix factors. The remaining13/17 rows
retain the same physical words, every terminal cell and both full parents. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenSevenEarlier
open PhaseFortyThreeSevenSevenOpeningRows PhaseFortyThreeSevenEvenOpening
open PhaseFortyThreeSevenEightOpeningSources PhaseFortyThreeSevenEightFollowingSources
open PhaseFortyThreeSevenSixReverseZero PhaseFortyThreeSevenSevenSameJ
open PhaseFortyThreeSevenSevenSixtySources PhaseFortyThreeSevenSevenSixtyRefined
open PhaseFortyThreeThreeLater PhaseFortyThreeThreeSameJ
open PhaseFortyThreeThreeFiveFollowing PhaseFortyThreeThreeSixtySources
open PhaseFortyThreeSevenPhaseFortyTwoLower PhaseTwelveTwoSecondNineContinuation
open PhaseFortyThreeTwoFiftyFive PhaseFortyThreeTwoSixty
open PhaseFortyThreeSevenEightLeadingSources PhaseFortyThreeSevenSixZeroLateHeads
open PhaseFortyThreeSevenEightTwelveBound PhaseFortyThreeSevenEightTenFollowing
open PhaseFortyThreeSevenSixZeroLateRepeated PhaseFortyThreeSevenEightSixRemainingRows
open PhaseFortyThreeSevenEightElevenZeroFollowing
open PhaseFortyThreeSevenEightElevenZeroLower PhaseFortyThreeSevenEightElevenZeroExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

open PhaseFortyThreeSevenEightElevenOneFollowing
open PhaseFortyThreeSevenSixZeroLateThirteen

open PhaseFortyThreeSevenEightElevenOneThirteen

open PhaseFortyThreeSevenEightElevenOneSixteen
open PhaseFortyThreeSevenEightElevenOneNinePhaseFortySix
open PhaseFortyThreeSevenEightElevenOneNineOpeningRows

namespace PhaseFortyThreeSevenEightElevenOneSixteenPreimages

def onePhase46Tail (B : List Nat) : List Nat :=
  List.zipWith (·+·) (digits B 0++[4+exitCarry B 0])
    ((1+exitCarry B.reverse 1)::(digits B.reverse 1).reverse)

def tenPhase46Tail (B : List Nat) : List Nat :=
  List.zipWith (·+·) (digits B 1++[4+exitCarry B 1])
    (exitCarry B.reverse 1::(digits B.reverse 1).reverse)

private theorem one_ten_phase46_arithmetic (c : Nat) (hc : c≤1) :
    (1+c)/10=0 ∧ (1+c)%10=1+c ∧
      (10+c)/10=1 ∧ (10+c)%10=c := by
  exact ⟨by omega,by omega,by omega,by omega⟩

private theorem one_ten_suffix_head_upper (b c : Nat) (hc : c≤1) :
    b%10+1+c≤11 ∧ (b+1)%10+c≤10 := by
  exact ⟨by omega,by omega⟩

/-- The complete A.head1 factor has true low0/high1 suffix inlets. -/
theorem phase46_one_complete_factor (B : List Nat) (hB : bounded B) :
    elevenPhase46Tail (1::B)=3::onePhase46Tail B := by
  have hc : exitCarry B.reverse 1≤1 := exit_bound B.reverse 1 (by decide)
    (fun x hx => hB x (List.mem_reverse.mp hx))
  have hs := one_ten_phase46_arithmetic (exitCarry B.reverse 1) hc
  have hr : exitCarry (1::B).reverse 1=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hs.1
  unfold elevenPhase46Tail onePhase46Tail
  rw [hr,ffba_seven_six_zero_reverse_digits_cons 1 B 1]
  simp only [digits,exitCarry,List.cons_append,List.zipWith_cons_cons,hs.2.1,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]

/-- The complete A.head10 factor has true low1/high1 suffix inlets. -/
theorem phase46_ten_complete_factor (B : List Nat) (hB : bounded B) :
    elevenPhase46Tail (10::B)=3::tenPhase46Tail B := by
  have hc : exitCarry B.reverse 1≤1 := exit_bound B.reverse 1 (by decide)
    (fun x hx => hB x (List.mem_reverse.mp hx))
  have hs := one_ten_phase46_arithmetic (exitCarry B.reverse 1) hc
  have hr : exitCarry (10::B).reverse 1=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hs.2.2.1
  unfold elevenPhase46Tail tenPhase46Tail
  rw [hr,ffba_seven_six_zero_reverse_digits_cons 10 B 1]
  simp only [digits,exitCarry,List.cons_append,List.zipWith_cons_cons,hs.2.2.2,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]

/-- The empty B contributes [6]; it is not assigned a default head. -/
theorem one_phase46_tail_head_upper (B L : List Nat) (hB : bounded B)
    (hmap : L=onePhase46Tail B) : L.headD 0≤11 := by
  have hc : exitCarry B.reverse 1≤1 := exit_bound B.reverse 1 (by decide)
    (fun x hx => hB x (List.mem_reverse.mp hx))
  cases B with
  | nil =>
    have hL : L=[6] := by
      simpa only [onePhase46Tail,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        Nat.reduceAdd] using hmap
    simpa only [hL,List.headD_cons] using (by decide : (6:Nat)≤11)
  | cons b C =>
    have hhead : L.headD 0=b%10+1+exitCarry (b::C).reverse 1 := by
      have hh := congrArg (fun A : List Nat => A.headD 0) hmap
      simpa only [onePhase46Tail,digits,List.cons_append,List.zipWith_cons_cons,
        List.headD_cons,Nat.add_zero,Nat.add_assoc] using hh
    rw [hhead]
    exact (one_ten_suffix_head_upper b (exitCarry (b::C).reverse 1) hc).1

/-- This bound includes the empty suffix border [6]. No t16 premise is used. -/
theorem ten_phase46_tail_head_upper (B L : List Nat) (hB : bounded B)
    (hmap : L=tenPhase46Tail B) : L.headD 0≤10 := by
  have hc : exitCarry B.reverse 1≤1 := exit_bound B.reverse 1 (by decide)
    (fun x hx => hB x (List.mem_reverse.mp hx))
  cases B with
  | nil =>
    have hL : L=[6] := by
      simpa only [tenPhase46Tail,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        Nat.reduceAdd] using hmap
    simpa only [hL,List.headD_cons] using (by decide : (6:Nat)≤10)
  | cons b C =>
    have hhead : L.headD 0=(b+1)%10+exitCarry (b::C).reverse 1 := by
      have hh := congrArg (fun A : List Nat => A.headD 0) hmap
      simpa only [tenPhase46Tail,digits,List.cons_append,List.zipWith_cons_cons,
        List.headD_cons] using hh
    rw [hhead]
    exact (one_ten_suffix_head_upper b (exitCarry (b::C).reverse 1) hc).2

def SixteenPhase48SourceRows (d l u s z : Nat) : Prop :=
  (d=8 ∧ l=14 ∧ u=0 ∧ s=8 ∧ z=0) ∨
  (d=8 ∧ l=18 ∧ u=1 ∧ s=17 ∧ z=1) ∨
  (d=17 ∧ l=4 ∧ u=0 ∧ s=8 ∧ z=0) ∨
  (d=17 ∧ l=8 ∧ u=1 ∧ s=17 ∧ z=1)

private theorem sixteen_phase48_middle_scalar (d s v z : Nat)
    (hs : s≤18) (hv : v≤1) (hz : z=(s+v)/10)
    (hd : d=8 ∨ d=17)
    (hhead : 16=(s+d/10)%10+(d+z)%10) :
    (s=8 ∧ z=0) ∨ (s=17 ∧ z=1) := by
  have hzbit : z≤1 := by omega
  rcases hd with rfl | rfl
  all_goals
    simp only [Nat.reduceDiv,Nat.add_zero] at hhead
    by_cases hz0 : z=0
    · exact Or.inl ⟨by omega,hz0⟩
    · have hz1 : z=1 := by omega
      exact Or.inr ⟨by omega,hz1⟩

private theorem sixteen_phase48_source_scalar (d l u s v z : Nat)
    (hl : l≤18) (hu : u≤1) (hs : s≤18) (hv : v≤1)
    (hsource : (d=8 ∧ (l+u)/10=1) ∨ (d=17 ∧ (l+u)/10=0))
    (haligned : s=l%10+(l+u)%10) (hz : z=(s+v)/10)
    (hhead : 16=(s+d/10)%10+(d+z)%10) :
    SixteenPhase48SourceRows d l u s z := by
  have hd : d=8 ∨ d=17 := hsource.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hmid := sixteen_phase48_middle_scalar d s v z hs hv hz hd hhead
  rcases hsource with ⟨hd,hquot⟩ | ⟨hd,hquot⟩
  · rcases hmid with ⟨hs8,hz0⟩ | ⟨hs17,hz1⟩
    · exact Or.inl ⟨hd,by omega,by omega,hs8,hz0⟩
    · exact Or.inr (Or.inl ⟨hd,by omega,by omega,hs17,hz1⟩)
  · rcases hmid with ⟨hs8,hz0⟩ | ⟨hs17,hz1⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hd,by omega,by omega,hs8,hz0⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hd,by omega,by omega,hs17,hz1⟩))

private theorem sixteen_phase48_eight_source_lower (l u s z : Nat)
    (h : SixteenPhase48SourceRows 8 l u s z) : 14≤l := by
  rcases h with h14 | h18 | h4 | h8
  · simpa only [h14.2.1] using (by decide : (14:Nat)≤14)
  · simpa only [h18.2.1] using (by decide : (14:Nat)≤18)
  · exact False.elim ((by decide : (8:Nat)≠17) h4.1)
  · exact False.elim ((by decide : (8:Nat)≠17) h8.1)

/-- The full terminal4 map constrains the same aligned source L.
Its actual low inlet is d/10 throughout. -/
theorem phase48_sixteen_aligned_source_rows
    (L U T : List Nat) (d : Nat) (hL : bounded L) (hU : bounded U)
    (hLne : L≠[]) (hUne : U≠[])
    (hUword : U=aligned L 0 1)
    (hsource : (d=8 ∧ exitCarry L.reverse 1=1) ∨
      (d=17 ∧ exitCarry L.reverse 1=0))
    (hmap : eightElevenPhase48Tail d U=(16::T)++[4]) :
    U=aligned L 0 1 ∧ eightElevenPhase48Tail d U=(16::T)++[4] ∧
      SixteenPhase48SourceRows d (L.headD 0) (exitCarry L.tail.reverse 1)
        (U.headD 0) (exitCarry U.reverse 0) := by
  obtain ⟨l,J,hLshape⟩ := List.exists_cons_of_ne_nil hLne
  have hl : L.headD 0≤18 := by
    have hh : l≤18 := hL l (by rw [hLshape]; exact List.mem_cons_self)
    simpa only [hLshape,List.headD_cons] using hh
  obtain ⟨s,V,hUshape⟩ := List.exists_cons_of_ne_nil hUne
  have hs : U.headD 0≤18 := by
    have hh : s≤18 := hU s (by rw [hUshape]; exact List.mem_cons_self)
    simpa only [hUshape,List.headD_cons] using hh
  have hu := ffba_seven_even_tail_bound L 1 hL (by decide)
  have hv := ffba_seven_even_tail_bound U 0 hU (by decide)
  have hLr := ffba_seven_even_reverse_head L 1 hLne
  have hUr := ffba_seven_even_reverse_head U 0 hUne
  have hquot : (d=8 ∧ (L.headD 0+exitCarry L.tail.reverse 1)/10=1) ∨
      (d=17 ∧ (L.headD 0+exitCarry L.tail.reverse 1)/10=0) := by
    simpa only [hLr] using hsource
  have hAligned : U.headD 0=L.headD 0%10+
      (L.headD 0+exitCarry L.tail.reverse 1)%10 := by
    simpa only [Nat.add_zero] using ffba_seven_even_aligned_head L U 0 1 hLne hUword
  have hfirst := ffba_seven_even_padded_head U (16::T) (d/10) 0
    ((d+exitCarry U.reverse 0)%10) (2+exitCarry U (d/10)) 4
    hUne (by intro hn; cases hn) hmap
  have hhead : 16=(U.headD 0+d/10)%10+(d+exitCarry U.reverse 0)%10 := by
    simpa only [List.headD_cons] using hfirst.symm
  have hrows := sixteen_phase48_source_scalar d (L.headD 0)
    (exitCarry L.tail.reverse 1) (U.headD 0) (exitCarry U.tail.reverse 0)
    (exitCarry U.reverse 0) hl hu hs hv hquot hAligned hUr hhead
  exact ⟨hUword,hmap,hrows⟩

/-- The complete phase46 border and complete phase48 terminal4 equation
are incompatible for either actual A.head1 or actual A.head10. -/
theorem phase46_one_ten_phase48_sixteen_impossible
    (A K D U T : List Nat) (hA : bounded A) (hK : bounded K) (hU : bounded U)
    (hAne : A≠[]) (hKne : K≠[]) (hUne : U≠[])
    (hAhead : A.headD 0=1 ∨ A.headD 0=10) (hKhead : K.headD 0=3)
    (hKr : exitCarry K.tail.reverse 1=1)
    (hDword : D=aligned K 1 1) (hDshape : D=8::U)
    (h46 : 11::K=sevenPhase46Residual (11::A) 1 0)
    (h48 : eightElevenPhase48Tail 8 U=(16::T)++[4]) : False := by
  obtain ⟨k,L,hKcons⟩ := List.exists_cons_of_ne_nil hKne
  have hk : k=3 := by simpa only [hKcons,List.headD_cons] using hKhead
  have hKshape : K=3::L := by simpa only [hk] using hKcons
  have hL : bounded L := by
    intro x hx
    apply hK x
    rw [hKshape]
    exact List.mem_cons_of_mem 3 hx
  have hLr : exitCarry L.reverse 1=1 := by
    simpa only [hKshape,List.tail_cons] using hKr
  have hUword : U=aligned L 0 1 := by
    have hh : D=aligned (3::L) 1 1 := by simpa only [hKshape] using hDword
    have hs := hh.trans (aligned_cons 3 L 1 1)
    have hDfull : D=8::aligned L 0 1 := by
      simpa only [hLr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hs
    exact (List.cons.inj (hDshape.symm.trans hDfull)).2
  have hLne : L≠[] := by
    intro hn
    apply hUne
    simpa only [hn,N152CarrySeparation.NeutralRunInverse.aligned,digits,List.reverse_nil,List.zipWith_nil_left] using hUword
  have hRows := phase48_sixteen_aligned_source_rows L U T 8 hL hU hLne hUne
    hUword (Or.inl ⟨rfl,hLr⟩) h48
  have hLower := sixteen_phase48_eight_source_lower (L.headD 0)
    (exitCarry L.tail.reverse 1) (U.headD 0) (exitCarry U.reverse 0) hRows.2.2
  have hKmap : K=elevenPhase46Tail A := by
    exact (List.cons.inj (h46.trans (phase46_eleven_complete_factor A hA))).2
  obtain ⟨a,B,hAcons⟩ := List.exists_cons_of_ne_nil hAne
  have hB : bounded B := by
    intro x hx
    apply hA x
    rw [hAcons]
    exact List.mem_cons_of_mem a hx
  have hUpper : L.headD 0≤11 := by
    rcases hAhead with hOne | hTen
    · have ha : a=1 := by simpa only [hAcons,List.headD_cons] using hOne
      have hAshape : A=1::B := by simpa only [ha] using hAcons
      have hh : 3::L=elevenPhase46Tail (1::B) := by
        simpa only [hKshape,hAshape] using hKmap
      rw [phase46_one_complete_factor B hB] at hh
      exact one_phase46_tail_head_upper B L hB (List.cons.inj hh).2
    · have ha : a=10 := by simpa only [hAcons,List.headD_cons] using hTen
      have hAshape : A=10::B := by simpa only [ha] using hAcons
      have hh : 3::L=elevenPhase46Tail (10::B) := by
        simpa only [hKshape,hAshape] using hKmap
      rw [phase46_ten_complete_factor B hB] at hh
      have hhUpper := ten_phase46_tail_head_upper B L hB (List.cons.inj hh).2
      exact Nat.le_trans hhUpper (by decide : (10:Nat)≤11)
  exact (by decide : ¬((14:Nat)≤11)) (Nat.le_trans hLower hUpper)

def SixteenPhase46SourceRows (o u a k r d : Nat) : Prop :=
  (o=13 ∧ u=0 ∧ a=6 ∧ k=8 ∧ r=0 ∧ d=17) ∨
  (o=17 ∧ u=1 ∧ a=15 ∧ k=8 ∧ r=0 ∧ d=17)

abbrev SixteenPhase46ActualRows (Q : Nat → List Nat) : Prop :=
  SixteenPhase46SourceRows ((Q 45).tail.tail.tail.headD 0)
    (exitCarry (Q 45).tail.tail.tail.tail.reverse 1)
    ((Q 46).tail.tail.headD 0) ((Q 47).tail.tail.headD 0)
    (exitCarry (Q 47).tail.tail.tail.reverse 1) ((Q 48).tail.tail.headD 0)

abbrev SixteenPhase48ActualPreimageTrace (Q : Nat → List Nat) : Prop :=
  ∃ L U S : List Nat,
    Q 47=16::11::8::L ∧ Q 48=14::3::17::U ∧ Q 49=7::8::11::16::S ∧
    bounded L ∧ bounded U ∧ L≠[] ∧ U≠[] ∧
    exitCarry L.reverse 1=0 ∧ U=aligned L 0 1 ∧
    eightElevenPhase48Tail 17 U=(16::S)++[4] ∧
    ((L.headD 0=4 ∧ exitCarry L.tail.reverse 1=0 ∧
        U.headD 0=8 ∧ exitCarry U.reverse 0=0) ∨
      (L.headD 0=8 ∧ exitCarry L.tail.reverse 1=1 ∧
        U.headD 0=17 ∧ exitCarry U.reverse 0=1))

abbrev ElevenOneSixteenPreimageJoinedTrace (Q : Nat → List Nat) : Prop :=
  (ElevenOneThirteenJoinedTrace Q ∧ ElevenOneSixteenTrace Q) ∧
    (ElevenOneEarlierSources Q ∧ ElevenPhase46ActualRows Q) ∧
    SixteenPhase46ActualRows Q ∧ SixteenPhase48ActualPreimageTrace Q

/-- The exact shared phase46 producer loses its first and third rows.
Both whole input producers remain before the actual same-word preimage. -/
theorem eleven_one_sixteen_preimage_sources
    (Q : Nat → List Nat) (hJoin : ElevenOneThirteenJoinedTrace Q)
    (h16 : (Q 49).tail.tail.tail.headD 0=16) :
    ElevenOneSixteenPreimageJoinedTrace Q := by
  have hSixteen := eleven_one_sixteen_sources Q hJoin h16
  have hEarlier : ElevenOneEarlierSources Q := hJoin.2.1
  have hFour := eleven_one_phase46_actual_rows Q hEarlier
  have hEven : SevenEvenOpeningTrace Q := hEarlier.2.1
  have hEight : SevenEightOpeningFacts Q := hEarlier.2.2.1
  have hPhase48 : SevenEightElevenPhase48Trace Q := hEarlier.2.2.2
  obtain ⟨S,D16,C16,F16,H16,q16,k16,r16,h49six,_⟩ := hSixteen.2
  obtain ⟨w,q,n,r,y,e,h,O,A,K,D,R,
    h45,h46,h47,h48,h49,hO,hA,hK,hD,hR,hOne,hAne,hKne,hDne,hRne,
    hqdef,hrdef,hedef,hqb,hrb,heb,hOf,hKf,hRf,hAword,hDword,
    hMap46,hMap48,hAO,hKO,hDK,hRK,hrows⟩ := hEven
  obtain ⟨hw5,hLset,hM9,hMr0,hPr1,hn46,hn47,hKr0,hy3,hYr0,hRr⟩ := hEight
  have hn : n=11 := by simpa only [h47,List.tail_cons,List.headD_cons] using hn47
  have hy : y=3 := by simpa only [h48,List.tail_cons,List.headD_cons] using hy3
  obtain ⟨d,U,h48new,hU,hUne,hULen,hd,hCut48⟩ := hPhase48
  have hDshape : D=d::U := by
    have hh : 14::3::D=14::3::d::U := by simpa only [hy] using h48.symm.trans h48new
    exact (List.cons.inj (List.cons.inj hh).2).2
  have h48actual : eightElevenPhase48Tail d U=(16::S)++[4] := by
    simpa only [h49six,List.tail_cons] using hCut48
  have h46actual : 11::K=sevenPhase46Residual (11::A) 1 0 := by
    simpa only [hn] using hMap46
  have hAactual : (Q 46).tail.tail.headD 0=A.headD 0 := by
    obtain ⟨a,B,hAshape⟩ := List.exists_cons_of_ne_nil hAne
    simp only [h46,hAshape,List.cons_append,List.tail_cons,List.headD_cons]
  have hRawRows : ElevenPhase46SourceRows (O.headD 0)
      (exitCarry O.tail.reverse 1) (A.headD 0) (K.headD 0)
      (exitCarry K.tail.reverse 1) (D.headD 0) := by
    have hh := hFour.2
    unfold ElevenPhase46ActualRows at hh
    simpa only [h45,h47,h48,List.tail_cons,hAactual] using hh
  have hRemaining : SixteenPhase46SourceRows (O.headD 0)
      (exitCarry O.tail.reverse 1) (A.headD 0) (K.headD 0)
      (exitCarry K.tail.reverse 1) (D.headD 0) := by
    rcases hRawRows with h10 | h13 | h15 | h17
    · have hd8 : d=8 := by
        simpa only [hDshape,List.headD_cons] using h10.2.2.2.2.2
      have hD8 : D=8::U := by simpa only [hd8] using hDshape
      have h48eight : eightElevenPhase48Tail 8 U=(16::S)++[4] := by
        simpa only [hd8] using h48actual
      exact False.elim (phase46_one_ten_phase48_sixteen_impossible A K D U S
        hA hK hU hAne hKne hUne (Or.inl h10.2.2.1)
        h10.2.2.2.1 h10.2.2.2.2.1 hDword hD8 h46actual h48eight)
    · exact Or.inl h13
    · have hd8 : d=8 := by
        simpa only [hDshape,List.headD_cons] using h15.2.2.2.2.2
      have hD8 : D=8::U := by simpa only [hd8] using hDshape
      have h48eight : eightElevenPhase48Tail 8 U=(16::S)++[4] := by
        simpa only [hd8] using h48actual
      exact False.elim (phase46_one_ten_phase48_sixteen_impossible A K D U S
        hA hK hU hAne hKne hUne (Or.inr h15.2.2.1)
        h15.2.2.2.1 h15.2.2.2.2.1 hDword hD8 h46actual h48eight)
    · exact Or.inr h17
  have hKD : K.headD 0=8 ∧ exitCarry K.tail.reverse 1=0 ∧ D.headD 0=17 := by
    rcases hRemaining with ⟨ho,hu,ha,hk,hr,hd⟩ | ⟨ho,hu,ha,hk,hr,hd⟩
    all_goals exact ⟨hk,hr,hd⟩
  obtain ⟨k,L,hKcons⟩ := List.exists_cons_of_ne_nil hKne
  have hk : k=8 := by simpa only [hKcons,List.headD_cons] using hKD.1
  have hKshape : K=8::L := by simpa only [hk] using hKcons
  have hL : bounded L := by
    intro x hx
    apply hK x
    rw [hKshape]
    exact List.mem_cons_of_mem 8 hx
  have hLr : exitCarry L.reverse 1=0 := by
    simpa only [hKshape,List.tail_cons] using hKD.2.1
  have hd17 : d=17 := by simpa only [hDshape,List.headD_cons] using hKD.2.2
  have hD17 : D=17::U := by simpa only [hd17] using hDshape
  have hUword : U=aligned L 0 1 := by
    have hh : D=aligned (8::L) 1 1 := by simpa only [hKshape] using hDword
    have hs := hh.trans (aligned_cons 8 L 1 1)
    have hDfull : D=17::aligned L 0 1 := by
      simpa only [hLr,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hs
    exact (List.cons.inj (hD17.symm.trans hDfull)).2
  have hLne : L≠[] := by
    intro hn
    apply hUne
    simpa only [hn,N152CarrySeparation.NeutralRunInverse.aligned,digits,List.reverse_nil,List.zipWith_nil_left] using hUword
  have h48full : eightElevenPhase48Tail 17 U=(16::S)++[4] := by
    simpa only [hd17] using h48actual
  have hPull := phase48_sixteen_aligned_source_rows L U S 17 hL hU hLne hUne
    hUword (Or.inr ⟨rfl,hLr⟩) h48full
  have hPair : (L.headD 0=4 ∧ exitCarry L.tail.reverse 1=0 ∧
        U.headD 0=8 ∧ exitCarry U.reverse 0=0) ∨
      (L.headD 0=8 ∧ exitCarry L.tail.reverse 1=1 ∧
        U.headD 0=17 ∧ exitCarry U.reverse 0=1) := by
    have hh := hPull.2.2
    rcases hh with h14 | h18 | h4 | h8
    · exact False.elim ((by decide : (17:Nat)≠8) h14.1)
    · exact False.elim ((by decide : (17:Nat)≠8) h18.1)
    · exact Or.inl h4.2
    · exact Or.inr h8.2
  have hActualRows : SixteenPhase46ActualRows Q := by
    unfold SixteenPhase46ActualRows
    simpa only [h45,h47,h48,List.tail_cons,hAactual] using hRemaining
  have hTrace : SixteenPhase48ActualPreimageTrace Q := by
    refine ⟨L,U,S,?_,?_,h49six,hL,hU,hLne,hUne,hLr,hUword,h48full,hPair⟩
    · simpa only [hn,hKshape] using h47
    · simpa only [hy,hD17] using h48
  exact ⟨hSixteen,hFour,hActualRows,hTrace⟩

theorem returning_phase43_seven_eight_eleven_one_sixteen_preimages
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  ((((
    (
    (
    (
    (((((((((((SevenContinuationTrace Q ∧ SevenPhase42LowerTrace Q ∧
      (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧
      SevenSevenOpeningFacts Q ∧ SevenEvenOpeningTrace Q ∧ SevenEightOpeningFacts Q) ∧ SevenEightFollowingHeadFacts Q) ∧
      SevenEightLeadingTrace Q ∧ SevenEightFollowingPortFacts Q) ∧
      (Q 49).tail.tail.headD 0≠13 ∧ (Q 49).tail.tail.headD 0≤12 ∧
      (Q 53).tail.tail.headD 0≠9 ∧ (Q 53).tail.tail.headD 0≠14 ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        exitCarry (Q 51).tail.tail.tail.reverse 1=0)) ∧
      ((Q 49).tail.tail.headD 0=10 →
        SevenEightTenFollowingTrace Q ∧ (Q 53).tail.tail.tail.headD 0≤4 ∧
          exitCarry (Q 53).tail.tail.tail.reverse 1=0)) ∧ SevenEightSixRemainingRowsFacts Q
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenZeroFollowingTrace Q ∧
        (Q 49).tail.tail.tail.headD 0≤7 ∧ (Q 49).tail.tail.tail.tail≠[])
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenPhase48Trace Q ∧
        (Q 49).tail.tail.tail.headD 0=7 ∧ 9≤(Q 53).tail.tail.tail.headD 0)
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenZeroJointTrace Q ∧ False)
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        (
    SevenEightLeadingTrace Q ∧ SevenEightSixRemainingRowsFacts Q ∧
      SevenEightElevenOneFollowingTrace Q ∧
      9≤(Q 49).tail.tail.tail.headD 0 ∧ (Q 49).tail.tail.tail.headD 0≤17 ∧
      (Q 49).tail.tail.tail.headD 0≠13 ∧
      4≤(Q 53).tail.tail.tail.headD 0 ∧ (Q 53).tail.tail.tail.headD 0≤13
        ) ∧ (
    SevenEightElevenOneFollowingTrace Q ∧ SevenEvenOpeningTrace Q ∧
      SevenEightOpeningFacts Q ∧ SevenEightElevenPhase48Trace Q
        ))) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      ElevenOneThirteenJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenPreimageJoinedTrace Q) := by
  have hKeep := returning_phase43_seven_eight_eleven_one_sixteen Q h hsix hp hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone h16
  have hJoin : ElevenOneThirteenJoinedTrace Q := hKeep.1.2 h11 hone
  exact eleven_one_sixteen_preimage_sources Q hJoin h16

theorem returning_phase12_two_second9_seven_eight_eleven_one_sixteen_preimages
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  ((((
    (
    (
    (
    (((((((((((SecondNineContinuationTrace Q ∧ SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧
      (Q 49).headD 0=7) ∧ SevenSevenEarlierTrace Q) ∧
      SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧
      SevenSevenOpeningFacts Q ∧ SevenEvenOpeningTrace Q ∧ SevenEightOpeningFacts Q) ∧ SevenEightFollowingHeadFacts Q) ∧
      SevenEightLeadingTrace Q ∧ SevenEightFollowingPortFacts Q) ∧
      (Q 49).tail.tail.headD 0≠13 ∧ (Q 49).tail.tail.headD 0≤12 ∧
      (Q 53).tail.tail.headD 0≠9 ∧ (Q 53).tail.tail.headD 0≠14 ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        exitCarry (Q 51).tail.tail.tail.reverse 1=0)) ∧
      ((Q 49).tail.tail.headD 0=10 →
        SevenEightTenFollowingTrace Q ∧ (Q 53).tail.tail.tail.headD 0≤4 ∧
          exitCarry (Q 53).tail.tail.tail.reverse 1=0)) ∧ SevenEightSixRemainingRowsFacts Q
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenZeroFollowingTrace Q ∧
        (Q 49).tail.tail.tail.headD 0≤7 ∧ (Q 49).tail.tail.tail.tail≠[])
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenPhase48Trace Q ∧
        (Q 49).tail.tail.tail.headD 0=7 ∧ 9≤(Q 53).tail.tail.tail.headD 0)
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenZeroJointTrace Q ∧ False)
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        (
    SevenEightLeadingTrace Q ∧ SevenEightSixRemainingRowsFacts Q ∧
      SevenEightElevenOneFollowingTrace Q ∧
      9≤(Q 49).tail.tail.tail.headD 0 ∧ (Q 49).tail.tail.tail.headD 0≤17 ∧
      (Q 49).tail.tail.tail.headD 0≠13 ∧
      4≤(Q 53).tail.tail.tail.headD 0 ∧ (Q 53).tail.tail.tail.headD 0≤13
        ) ∧ (
    SevenEightElevenOneFollowingTrace Q ∧ SevenEvenOpeningTrace Q ∧
      SevenEightOpeningFacts Q ∧ SevenEightElevenPhase48Trace Q
        ))) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      ElevenOneThirteenJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenPreimageJoinedTrace Q) := by
  have hKeep := returning_phase12_two_second9_seven_eight_eleven_one_sixteen Q h P hrow12 h9 hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone h16
  have hJoin : ElevenOneThirteenJoinedTrace Q := hKeep.1.2 h11 hone
  exact eleven_one_sixteen_preimage_sources Q hJoin h16

end PhaseFortyThreeSevenEightElevenOneSixteenPreimages
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneSixteenPreimages.phase46_one_complete_factor
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneSixteenPreimages.phase46_ten_complete_factor
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneSixteenPreimages.one_phase46_tail_head_upper
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneSixteenPreimages.ten_phase46_tail_head_upper
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneSixteenPreimages.phase48_sixteen_aligned_source_rows
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneSixteenPreimages.phase46_one_ten_phase48_sixteen_impossible
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneSixteenPreimages.eleven_one_sixteen_preimage_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneSixteenPreimages.returning_phase43_seven_eight_eleven_one_sixteen_preimages
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneSixteenPreimages.returning_phase12_two_second9_seven_eight_eleven_one_sixteen_preimages
