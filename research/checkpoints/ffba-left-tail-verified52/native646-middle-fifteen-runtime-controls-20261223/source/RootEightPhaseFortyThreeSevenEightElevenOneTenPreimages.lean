import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneTen
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneSixteenPreimages

/-! Actual t10 phase48 preimages exclude the phase45 fourth13/15 rows.
The complete physical parents and all terminal cells remain. -/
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

open PhaseFortyThreeSevenEightElevenOneTen
open PhaseFortyThreeSevenEightElevenOneSixteenPreimages

namespace PhaseFortyThreeSevenEightElevenOneTenPreimages

theorem phase48_target_ten_source_head
    (d s t : Nat) (hs : s≤18) (ht : t≤1) (hd : d=8 ∨ d=17)
    (hhead : (s+d/10)%10+(d+(s+t)/10)%10=10) :
    s=2 ∨ s=11 := by
  have hc : (s+t)/10=0 ∨ (s+t)/10=1 := by omega
  rcases hd with hd8 | hd17
  · subst d
    have hm : (8+(s+t)/10)%10=8+(s+t)/10 :=
      Nat.mod_eq_of_lt (by omega)
    have he : s%10+(s+t)/10=2 := by
      simp only [Nat.reduceDiv,Nat.add_zero,hm] at hhead
      omega
    rcases hc with hc0 | hc1
    · have hsl : s<10 := by omega
      have hsm : s%10=s := Nat.mod_eq_of_lt hsl
      exact Or.inl (by omega)
    · have hsg : 10≤s := by
        by_cases hge : 10≤s
        · exact hge
        · have hsl : s<10 := by omega
          have hsm : s%10=s := Nat.mod_eq_of_lt hsl
          omega
      have hsm : s%10=s-10 := by omega
      exact Or.inr (by omega)
  · subst d
    have hm : (17+(s+t)/10)%10=7+(s+t)/10 := by omega
    have he : (s+1)%10+(s+t)/10=3 := by
      simp only [Nat.reduceDiv,hm] at hhead
      omega
    rcases hc with hc0 | hc1
    · by_cases hs9 : s=9
      · have hsm : (s+1)%10=0 := by
          simp only [hs9,Nat.reduceAdd,Nat.reduceMod]
        omega
      · have hsl : s+1<10 := by omega
        have hsm : (s+1)%10=s+1 := Nat.mod_eq_of_lt hsl
        exact Or.inl (by omega)
    · have hsg : 9≤s := by omega
      have hsm : (s+1)%10=s-9 := by omega
      exact Or.inr (by omega)

theorem phase48_target_ten_aligned_preimages
    (d l q s t r : Nat) (hl : l≤18) (hq : q≤1) (ht : t≤1)
    (hL : (l+q)/10=r) (hs : s=l%10+(l+q)%10)
    (hd : (d=8 ∧ r=1) ∨ (d=17 ∧ r=0))
    (hhead : (s+d/10)%10+(d+(s+t)/10)%10=10) :
    (d=8 ∧ r=1 ∧
      ((l=11 ∧ q=0 ∧ s=2) ∨ (l=15 ∧ q=1 ∧ s=11))) ∨
    (d=17 ∧ r=0 ∧
      ((l=1 ∧ q=0 ∧ s=2) ∨ (l=5 ∧ q=1 ∧ s=11))) := by
  have hm0 : l%10<10 := Nat.mod_lt _ (by decide)
  have hm1 : (l+q)%10<10 := Nat.mod_lt _ (by decide)
  have hs18 : s≤18 := by omega
  have hds : d=8 ∨ d=17 := by
    rcases hd with h8 | h17
    · exact Or.inl h8.1
    · exact Or.inr h17.1
  have hrows := phase48_target_ten_source_head d s t hs18 ht hds hhead
  rcases hd with ⟨hd8,hr1⟩ | ⟨hd17,hr0⟩
  · refine Or.inl ⟨hd8,hr1,?_⟩
    have hl10 : 10≤l := by
      by_cases hten : 10≤l
      · exact hten
      · have hl9 : l=9 := by omega
        have hq1 : q=1 := by omega
        have hs9 : s=9 := by
          simpa only [hl9,hq1,Nat.reduceAdd,Nat.reduceMod] using hs
        rcases hrows with hs2 | hs11 <;> omega
    have hlm : l%10=l-10 := by omega
    have hlqm : (l+q)%10=l+q-10 := by omega
    have hlinear : s+20=2*l+q := by omega
    rcases hrows with hs2 | hs11
    · exact Or.inl ⟨by omega,by omega,hs2⟩
    · exact Or.inr ⟨by omega,by omega,hs11⟩
  · refine Or.inr ⟨hd17,hr0,?_⟩
    have hlq : l+q<10 := by omega
    have hlm : l%10=l := Nat.mod_eq_of_lt (by omega)
    have hlqm : (l+q)%10=l+q := Nat.mod_eq_of_lt hlq
    have hlinear : s=2*l+q := by omega
    rcases hrows with hs2 | hs11
    · exact Or.inl ⟨by omega,by omega,hs2⟩
    · exact Or.inr ⟨by omega,by omega,hs11⟩


def TenPhase48SourceRows (d r l q s : Nat) : Prop :=
  (d=8 ∧ r=1 ∧ ((l=11 ∧ q=0 ∧ s=2) ∨ (l=15 ∧ q=1 ∧ s=11))) ∨
  (d=17 ∧ r=0 ∧ ((l=1 ∧ q=0 ∧ s=2) ∨ (l=5 ∧ q=1 ∧ s=11)))

private theorem ten_phase48_eight_source_lower (l q s : Nat)
    (h : TenPhase48SourceRows 8 1 l q s) : 11≤l := by
  rcases h with h8 | h17
  · rcases h8.2.2 with h11 | h15
    · simpa only [h11.1] using (by decide : (11:Nat)≤11)
    · simpa only [h15.1] using (by decide : (11:Nat)≤15)
  · exact False.elim ((by decide : (8:Nat)≠17) h17.1)

/-- Both complete equations remain. The true low inlet is d/10. -/
theorem phase48_ten_aligned_source_rows
    (L U T : List Nat) (d : Nat) (hL : bounded L) (hU : bounded U)
    (hLne : L≠[]) (hUne : U≠[])
    (hUword : U=aligned L 0 1)
    (hsource : (d=8 ∧ exitCarry L.reverse 1=1) ∨
      (d=17 ∧ exitCarry L.reverse 1=0))
    (hmap : eightElevenPhase48Tail d U=(10::T)++[4]) :
    U=aligned L 0 1 ∧ eightElevenPhase48Tail d U=(10::T)++[4] ∧
      TenPhase48SourceRows d (exitCarry L.reverse 1) (L.headD 0)
        (exitCarry L.tail.reverse 1) (U.headD 0) := by
  obtain ⟨l,J,hLshape⟩ := List.exists_cons_of_ne_nil hLne
  have hl : L.headD 0≤18 := by
    have hh : l≤18 := hL l (by rw [hLshape]; exact List.mem_cons_self)
    simpa only [hLshape,List.headD_cons] using hh
  have hu := ffba_seven_even_tail_bound L 1 hL (by decide)
  have hv := ffba_seven_even_tail_bound U 0 hU (by decide)
  have hLr := ffba_seven_even_reverse_head L 1 hLne
  have hUr := ffba_seven_even_reverse_head U 0 hUne
  have hAligned : U.headD 0=L.headD 0%10+
      (L.headD 0+exitCarry L.tail.reverse 1)%10 := by
    simpa only [Nat.add_zero] using ffba_seven_even_aligned_head L U 0 1 hLne hUword
  have hfirst := ffba_seven_even_padded_head U (10::T) (d/10) 0
    ((d+exitCarry U.reverse 0)%10) (2+exitCarry U (d/10)) 4
    hUne (by intro hn; cases hn) hmap
  have hhead : (U.headD 0+d/10)%10+
      (d+(U.headD 0+exitCarry U.tail.reverse 0)/10)%10=10 := by
    have hh : (U.headD 0+d/10)%10+(d+exitCarry U.reverse 0)%10=10 := by
      simpa only [List.headD_cons] using hfirst
    simpa only [hUr] using hh
  have hRows := phase48_target_ten_aligned_preimages d (L.headD 0)
    (exitCarry L.tail.reverse 1) (U.headD 0) (exitCarry U.tail.reverse 0)
    (exitCarry L.reverse 1) hl hu hv hLr.symm hAligned hsource hhead
  exact ⟨hUword,hmap,hRows⟩

/-- The same L has head at least11 from terminal4 and at most10 from
the complete phase46 residual. Empty residual borders remain covered. -/
theorem phase46_ten_phase48_ten_impossible
    (A K D U T : List Nat) (hA : bounded A) (hK : bounded K) (hU : bounded U)
    (hAne : A≠[]) (hKne : K≠[]) (hUne : U≠[])
    (hAhead : A.headD 0=10) (hKhead : K.headD 0=3)
    (hKr : exitCarry K.tail.reverse 1=1)
    (hDword : D=aligned K 1 1) (hDshape : D=8::U)
    (h46 : 11::K=sevenPhase46Residual (11::A) 1 0)
    (h48 : eightElevenPhase48Tail 8 U=(10::T)++[4]) : False := by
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
  have hRows := phase48_ten_aligned_source_rows L U T 8 hL hU hLne hUne
    hUword (Or.inl ⟨rfl,hLr⟩) h48
  have hRows1 : TenPhase48SourceRows 8 1 (L.headD 0)
      (exitCarry L.tail.reverse 1) (U.headD 0) := by
    simpa only [hLr] using hRows.2.2
  have hLower := ten_phase48_eight_source_lower (L.headD 0)
    (exitCarry L.tail.reverse 1) (U.headD 0) hRows1
  have hKmap : K=elevenPhase46Tail A := by
    exact (List.cons.inj (h46.trans (phase46_eleven_complete_factor A hA))).2
  obtain ⟨a,B,hAcons⟩ := List.exists_cons_of_ne_nil hAne
  have ha : a=10 := by simpa only [hAcons,List.headD_cons] using hAhead
  have hAshape : A=10::B := by simpa only [ha] using hAcons
  have hB : bounded B := by
    intro x hx
    apply hA x
    rw [hAshape]
    exact List.mem_cons_of_mem 10 hx
  have hh : 3::L=elevenPhase46Tail (10::B) := by
    simpa only [hKshape,hAshape] using hKmap
  rw [phase46_ten_complete_factor B hB] at hh
  have hUpper := ten_phase46_tail_head_upper B L hB (List.cons.inj hh).2
  exact (by decide : ¬((11:Nat)≤10)) (Nat.le_trans hLower hUpper)

private theorem ten_phase48_seventeen_source_upper (l q s : Nat)
    (h : TenPhase48SourceRows 17 0 l q s) : l≤5 := by
  rcases h with h8 | h17
  · exact False.elim ((by decide : (17:Nat)≠8) h8.1)
  · rcases h17.2.2 with h1 | h5
    · simpa only [h1.1] using (by decide : (1:Nat)≤5)
    · simpa only [h5.1] using (by decide : (5:Nat)≤5)

/-- The complete A.head6 phase46 residual gives head at least6,
while the SAME source of the full target10 cut has head at most5. -/
theorem phase46_six_phase48_ten_impossible
    (A K D U T : List Nat) (hA : bounded A) (hK : bounded K) (hU : bounded U)
    (hAne : A≠[]) (hKne : K≠[]) (hUne : U≠[])
    (hAhead : A.headD 0=6) (hKhead : K.headD 0=8)
    (hKr : exitCarry K.tail.reverse 1=0)
    (hDword : D=aligned K 1 1) (hDshape : D=17::U)
    (h46 : 11::K=sevenPhase46Residual (11::A) 1 0)
    (h48 : eightElevenPhase48Tail 17 U=(10::T)++[4]) : False := by
  obtain ⟨k,L,hKcons⟩ := List.exists_cons_of_ne_nil hKne
  have hk : k=8 := by simpa only [hKcons,List.headD_cons] using hKhead
  have hKshape : K=8::L := by simpa only [hk] using hKcons
  have hL : bounded L := by
    intro x hx
    apply hK x
    rw [hKshape]
    exact List.mem_cons_of_mem 8 hx
  have hLr : exitCarry L.reverse 1=0 := by
    simpa only [hKshape,List.tail_cons] using hKr
  have hUword : U=aligned L 0 1 := by
    have hh : D=aligned (8::L) 1 1 := by simpa only [hKshape] using hDword
    have hs := hh.trans (aligned_cons 8 L 1 1)
    have hDfull : D=17::aligned L 0 1 := by
      simpa only [hLr,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hs
    exact (List.cons.inj (hDshape.symm.trans hDfull)).2
  have hLne : L≠[] := by
    intro hn
    apply hUne
    simpa only [hn,N152CarrySeparation.NeutralRunInverse.aligned,digits,List.reverse_nil,List.zipWith_nil_left] using hUword
  have hRows := phase48_ten_aligned_source_rows L U T 17 hL hU hLne hUne
    hUword (Or.inr ⟨rfl,hLr⟩) h48
  have hRows0 : TenPhase48SourceRows 17 0 (L.headD 0)
      (exitCarry L.tail.reverse 1) (U.headD 0) := by
    simpa only [hLr] using hRows.2.2
  have hUpper := ten_phase48_seventeen_source_upper (L.headD 0)
    (exitCarry L.tail.reverse 1) (U.headD 0) hRows0
  have hKmap : K=elevenPhase46Tail A := by
    exact (List.cons.inj (h46.trans (phase46_eleven_complete_factor A hA))).2
  obtain ⟨a,B,hAcons⟩ := List.exists_cons_of_ne_nil hAne
  have ha : a=6 := by simpa only [hAcons,List.headD_cons] using hAhead
  have hAshape : A=6::B := by simpa only [ha] using hAcons
  have hB : bounded B := by
    intro x hx
    apply hA x
    rw [hAshape]
    exact List.mem_cons_of_mem 6 hx
  have hh : 8::L=elevenPhase46Tail (6::B) := by
    simpa only [hKshape,hAshape] using hKmap
  rw [phase46_six_complete_factor B hB] at hh
  have hLower := six_phase46_tail_head_lower B L (List.cons.inj hh).2
  exact (by decide : ¬((6:Nat)≤5)) (Nat.le_trans hLower hUpper)

def TenPhase46SourceRows (o u a k r d : Nat) : Prop :=
  (o=10 ∧ u=1 ∧ a=1 ∧ k=3 ∧ r=1 ∧ d=8) ∨
  (o=17 ∧ u=1 ∧ a=15 ∧ k=8 ∧ r=0 ∧ d=17)

abbrev TenPhase46ActualRows (Q : Nat → List Nat) : Prop :=
  TenPhase46SourceRows ((Q 45).tail.tail.tail.headD 0)
    (exitCarry (Q 45).tail.tail.tail.tail.reverse 1)
    ((Q 46).tail.tail.headD 0) ((Q 47).tail.tail.headD 0)
    (exitCarry (Q 47).tail.tail.tail.reverse 1) ((Q 48).tail.tail.headD 0)

abbrev ElevenOneTenPhase46JoinedTrace (Q : Nat → List Nat) : Prop :=
  ElevenOneTenJoinedTrace Q ∧
    (ElevenOneEarlierSources Q ∧ ElevenPhase46ActualRows Q) ∧
    TenPhase46ActualRows Q ∧ (Q 45).tail.tail.tail.headD 0≠13 ∧
      (Q 45).tail.tail.tail.headD 0≠15

private theorem ten_phase46_rows_exclusions (o u a k r d : Nat)
    (h : TenPhase46SourceRows o u a k r d) : o≠13 ∧ o≠15 := by
  rcases h with h10 | h17
  · simpa only [h10.1] using (by decide : (10:Nat)≠13 ∧ (10:Nat)≠15)
  · simpa only [h17.1] using (by decide : (17:Nat)≠13 ∧ (17:Nat)≠15)

/-- Both full parent producers remain. The incompatible fourth13/15 rows
are removed; every remaining actual carry is retained in its original row. -/
theorem eleven_one_ten_preimage_sources
    (Q : Nat → List Nat) (hTen : ElevenOneTenJoinedTrace Q) :
    ElevenOneTenPhase46JoinedTrace Q := by
  have hEarlier : ElevenOneEarlierSources Q := hTen.1.2.1
  have hFour := eleven_one_phase46_actual_rows Q hEarlier
  have hEven : SevenEvenOpeningTrace Q := hEarlier.2.1
  have hEight : SevenEightOpeningFacts Q := hEarlier.2.2.1
  have hPhase48 : SevenEightElevenPhase48Trace Q := hEarlier.2.2.2
  obtain ⟨c10,b10,a10,q10,g10,v10,S,D10,C10,F10,H10,h49ten,_⟩ := hTen.2.2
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
  have h48actual : eightElevenPhase48Tail d U=(10::S)++[4] := by
    simpa only [h49ten,List.tail_cons] using hCut48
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
  have hRemaining : TenPhase46SourceRows (O.headD 0)
      (exitCarry O.tail.reverse 1) (A.headD 0) (K.headD 0)
      (exitCarry K.tail.reverse 1) (D.headD 0) := by
    rcases hRawRows with h10 | h13 | h15 | h17
    · exact Or.inl h10
    · have hd17 : d=17 := by
        simpa only [hDshape,List.headD_cons] using h13.2.2.2.2.2
      have hD17 : D=17::U := by simpa only [hd17] using hDshape
      have h48seventeen : eightElevenPhase48Tail 17 U=(10::S)++[4] := by
        simpa only [hd17] using h48actual
      exact False.elim (phase46_six_phase48_ten_impossible A K D U S
        hA hK hU hAne hKne hUne h13.2.2.1 h13.2.2.2.1
        h13.2.2.2.2.1 hDword hD17 h46actual h48seventeen)
    · have hd8 : d=8 := by
        simpa only [hDshape,List.headD_cons] using h15.2.2.2.2.2
      have hD8 : D=8::U := by simpa only [hd8] using hDshape
      have h48eight : eightElevenPhase48Tail 8 U=(10::S)++[4] := by
        simpa only [hd8] using h48actual
      exact False.elim (phase46_ten_phase48_ten_impossible A K D U S
        hA hK hU hAne hKne hUne h15.2.2.1 h15.2.2.2.1
        h15.2.2.2.2.1 hDword hD8 h46actual h48eight)
    · exact Or.inr h17
  have hActualRows : TenPhase46ActualRows Q := by
    unfold TenPhase46ActualRows
    simpa only [h45,h47,h48,List.tail_cons,hAactual] using hRemaining
  have hExclusions : (Q 45).tail.tail.tail.headD 0≠13 ∧
      (Q 45).tail.tail.tail.headD 0≠15 := by
    have hh := ten_phase46_rows_exclusions (O.headD 0)
      (exitCarry O.tail.reverse 1) (A.headD 0) (K.headD 0)
      (exitCarry K.tail.reverse 1) (D.headD 0) hRemaining
    simpa only [h45,List.tail_cons] using hh
  exact ⟨hTen,hFour,hActualRows,hExclusions⟩

theorem returning_phase43_seven_eight_eleven_one_ten_preimages
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  ((  ((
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
      (Q 49).tail.tail.tail.headD 0=10 → ElevenOneTenJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=10 →
      ElevenOneTenPhase46JoinedTrace Q) := by
  have hKeep := returning_phase43_seven_eight_eleven_one_ten Q h hsix hp hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hc1 ht10
  exact eleven_one_ten_preimage_sources Q (hKeep.2 h11 hc1 ht10)

theorem returning_phase12_two_second9_seven_eight_eleven_one_ten_preimages
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  ((  ((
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
      (Q 49).tail.tail.tail.headD 0=10 → ElevenOneTenJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=10 →
      ElevenOneTenPhase46JoinedTrace Q) := by
  have hKeep := returning_phase12_two_second9_seven_eight_eleven_one_ten Q h P hrow12 h9 hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hc1 ht10
  exact eleven_one_ten_preimage_sources Q (hKeep.2 h11 hc1 ht10)

end PhaseFortyThreeSevenEightElevenOneTenPreimages
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneTenPreimages.phase48_target_ten_source_head
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneTenPreimages.phase48_target_ten_aligned_preimages
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneTenPreimages.phase48_ten_aligned_source_rows
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneTenPreimages.phase46_ten_phase48_ten_impossible
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneTenPreimages.eleven_one_ten_preimage_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneTenPreimages.returning_phase43_seven_eight_eleven_one_ten_preimages
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneTenPreimages.returning_phase12_two_second9_seven_eight_eleven_one_ten_preimages
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneTenPreimages.phase46_six_phase48_ten_impossible
