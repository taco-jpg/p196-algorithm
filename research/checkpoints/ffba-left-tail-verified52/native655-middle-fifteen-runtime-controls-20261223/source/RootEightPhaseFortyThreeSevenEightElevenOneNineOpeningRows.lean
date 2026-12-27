import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneNinePhaseFortySix

/-! Shared actual phase46 preimages for the r11 branch. The t9 consumer
will reuse the preceding full-map coefficient13 exclusion. Source only. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenEvenOpening
open PhaseFortyThreeSevenEightOpeningSources
open PhaseFortyThreeSevenEightElevenZeroLower
open PhaseFortyThreeSevenEightElevenOneFollowing
open PhaseFortyThreeSevenEightElevenOneThirteen
open PhaseFortyThreeSevenEightElevenOneNine
open PhaseFortyThreeSevenEightElevenOneNinePhaseFortySix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeSevenEightElevenOneNineOpeningRows

def ElevenPhase46SourceRows (o u a k r d : Nat) : Prop :=
  (o=10 ∧ u=1 ∧ a=1 ∧ k=3 ∧ r=1 ∧ d=8) ∨
  (o=13 ∧ u=0 ∧ a=6 ∧ k=8 ∧ r=0 ∧ d=17) ∨
  (o=15 ∧ u=0 ∧ a=10 ∧ k=3 ∧ r=1 ∧ d=8) ∨
  (o=17 ∧ u=1 ∧ a=15 ∧ k=8 ∧ r=0 ∧ d=17)

private theorem aligned_eight_seventeen_rows
    (k r d : Nat) (hr : r≤1) (hk : (k+r)/10=0)
    (hd : d=(k+1)%10+(k+r)%10) (hset : d=8 ∨ d=17) :
    (k=3 ∧ r=1 ∧ d=8) ∨ (k=8 ∧ r=0 ∧ d=17) := by
  have hks : k+r<10 := by omega
  rcases hset with h8 | h17
  · exact Or.inl ⟨by omega,by omega,h8⟩
  · exact Or.inr ⟨by omega,by omega,h17⟩

/-- No list context or independent carry choice enters this arithmetic. -/
theorem eleven_phase46_source_scalar
    (o u a v k r d : Nat) (ho : o≤18) (hu : u≤1) (hv : v≤1) (hr : r≤1)
    (hOr : (o+u)/10=1) (ha : a=o%10+(o+u)%10)
    (hk : k=(a+1)%10+1+(a+v)/10)
    (hKr : (k+r)/10=0) (hd : d=(k+1)%10+(k+r)%10)
    (hset : d=8 ∨ d=17) : ElevenPhase46SourceRows o u a k r d := by
  have hkd := aligned_eight_seventeen_rows k r d hr hKr hd hset
  have ho9 : 9≤o := by omega
  have ho10 : 10≤o := by
    by_cases hten : 10≤o
    · exact hten
    · have hoeq : o=9 := by omega
      have hueq : u=1 := by omega
      have haeq : a=9 := by omega
      rcases hkd with h3 | h8 <;> omega
  have hm : o%10=o-10 := by omega
  have hmu : (o+u)%10=o+u-10 := by omega
  have hlinear : a+20=2*o+u := by omega
  have ha17 : a≤17 := by omega
  rcases hkd with h3 | h8
  · by_cases hlo : a<9
    · have ha1 : a=1 := by
        have hmod : (a+1)%10=a+1 := by omega
        have hdiv : (a+v)/10=0 := by omega
        rw [hmod,hdiv] at hk
        omega
      exact Or.inl ⟨by omega,by omega,ha1,h3.1,h3.2.1,h3.2.2⟩
    · have ha10 : a=10 := by
        have hacases : a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 ∨
            a=14 ∨ a=15 ∨ a=16 ∨ a=17 := by omega
        have hvcases : v=0 ∨ v=1 := by omega
        rcases hacases with rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl <;>
          rcases hvcases with rfl | rfl <;>
          simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hk <;>
          first | decide | omega
      exact Or.inr (Or.inr (Or.inl
        ⟨by omega,by omega,ha10,h3.1,h3.2.1,h3.2.2⟩))
  · by_cases hlo : a<9
    · have ha6 : a=6 := by
        have hmod : (a+1)%10=a+1 := by omega
        have hdiv : (a+v)/10=0 := by omega
        rw [hmod,hdiv] at hk
        omega
      exact Or.inr (Or.inl
        ⟨by omega,by omega,ha6,h8.1,h8.2.1,h8.2.2⟩)
    · have ha15 : a=15 := by
        have hacases : a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 ∨
            a=14 ∨ a=15 ∨ a=16 ∨ a=17 := by omega
        have hvcases : v=0 ∨ v=1 := by omega
        rcases hacases with rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl <;>
          rcases hvcases with rfl | rfl <;>
          simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hk <;>
          first | decide | omega
      exact Or.inr (Or.inr (Or.inr
        ⟨by omega,by omega,ha15,h8.1,h8.2.1,h8.2.2⟩))

theorem phase46_eleven_aligned_source_rows
    (O A K D : List Nat) (hO : bounded O) (hA : bounded A) (hK : bounded K)
    (hOne : O≠[]) (hAne : A≠[]) (hKne : K≠[])
    (hOr : exitCarry O.reverse 1=1) (hKr : exitCarry K.reverse 1=0)
    (hAword : A=aligned O 0 1) (hDword : D=aligned K 1 1)
    (h46 : 11::K=sevenPhase46Residual (11::A) 1 0)
    (hDset : D.headD 0=8 ∨ D.headD 0=17) :
    A=aligned O 0 1 ∧ D=aligned K 1 1 ∧
      11::K=sevenPhase46Residual (11::A) 1 0 ∧
      ElevenPhase46SourceRows (O.headD 0) (exitCarry O.tail.reverse 1)
        (A.headD 0) (K.headD 0) (exitCarry K.tail.reverse 1) (D.headD 0) := by
  obtain ⟨o,P,hOshape⟩ := List.exists_cons_of_ne_nil hOne
  have ho : O.headD 0≤18 := by
    have hh : o≤18 := hO o (by rw [hOshape]; exact List.mem_cons_self)
    simpa only [hOshape,List.headD_cons] using hh
  have hu := ffba_seven_even_tail_bound O 1 hO (by decide)
  have hv := ffba_seven_even_tail_bound A 1 hA (by decide)
  have hr := ffba_seven_even_tail_bound K 1 hK (by decide)
  have hOrq : (O.headD 0+exitCarry O.tail.reverse 1)/10=1 :=
    (ffba_seven_even_reverse_head O 1 hOne).symm.trans hOr
  have hKrq : (K.headD 0+exitCarry K.tail.reverse 1)/10=0 :=
    (ffba_seven_even_reverse_head K 1 hKne).symm.trans hKr
  have hAhead : A.headD 0=O.headD 0%10+
      (O.headD 0+exitCarry O.tail.reverse 1)%10 := by
    simpa only [Nat.add_zero] using ffba_seven_even_aligned_head O A 0 1 hOne hAword
  have hDhead := ffba_seven_even_aligned_head K D 1 1 hKne hDword
  have hKmap : K=elevenPhase46Tail A := by
    have hh := h46.trans (phase46_eleven_complete_factor A hA)
    exact (List.cons.inj hh).2
  have hKfirst : K.headD 0=(A.headD 0+1)%10+1+exitCarry A.reverse 1 := by
    obtain ⟨a,B,hAshape⟩ := List.exists_cons_of_ne_nil hAne
    have hh := congrArg (fun L : List Nat => L.headD 0) hKmap
    simpa only [elevenPhase46Tail,hAshape,digits,List.cons_append,
      List.zipWith_cons_cons,List.headD_cons,Nat.add_assoc] using hh
  have hArq := ffba_seven_even_reverse_head A 1 hAne
  have hk : K.headD 0=(A.headD 0+1)%10+1+
      (A.headD 0+exitCarry A.tail.reverse 1)/10 := by
    simpa only [hArq] using hKfirst
  have hrows := eleven_phase46_source_scalar (O.headD 0)
    (exitCarry O.tail.reverse 1) (A.headD 0) (exitCarry A.tail.reverse 1)
    (K.headD 0) (exitCarry K.tail.reverse 1) (D.headD 0)
    ho hu hv hr hOrq hAhead hk hKrq hDhead hDset
  exact ⟨hAword,hDword,h46,hrows⟩

abbrev ElevenPhase46ActualRows (Q : Nat → List Nat) : Prop :=
  ElevenPhase46SourceRows ((Q 45).tail.tail.tail.headD 0)
    (exitCarry (Q 45).tail.tail.tail.tail.reverse 1)
    ((Q 46).tail.tail.headD 0) ((Q 47).tail.tail.headD 0)
    (exitCarry (Q 47).tail.tail.tail.reverse 1) ((Q 48).tail.tail.headD 0)

/-- This producer is shared by all r11/c1 rows. The phase46 terminal14
append stays in the actual equality; A is nonempty before its head is
transported across that append. -/
theorem eleven_one_phase46_actual_rows
    (Q : Nat → List Nat) (hEarlier : ElevenOneEarlierSources Q) :
    ElevenOneEarlierSources Q ∧ ElevenPhase46ActualRows Q := by
  have hKeep := hEarlier
  have hEven : SevenEvenOpeningTrace Q := hEarlier.2.1
  have hEight : SevenEightOpeningFacts Q := hEarlier.2.2.1
  have hPhase48 : SevenEightElevenPhase48Trace Q := hEarlier.2.2.2
  obtain ⟨w,q,n,r,y,e,h,O,A,K,D,R,
    h45,h46,h47,h48,h49,hO,hA,hK,hD,hR,hOne,hAne,hKne,hDne,hRne,
    hqdef,hrdef,hedef,hqb,hrb,heb,hOf,hKf,hRf,hAword,hDword,
    hMap46,hMap48,hAO,hKO,hDK,hRK,hrows⟩ := hEven
  obtain ⟨hw5,hLset,hM9,hMr0,hPr1,hn46,hn47,hKr0,hy3,hYr0,hRr⟩ := hEight
  have hn : n=11 := by simpa only [h47,List.tail_cons,List.headD_cons] using hn47
  have hy : y=3 := by simpa only [h48,List.tail_cons,List.headD_cons] using hy3
  have hOr : exitCarry O.reverse 1=1 := by simpa only [h45,List.tail_cons] using hPr1
  have hKr : exitCarry K.reverse 1=0 := by simpa only [h47,List.tail_cons] using hKr0
  obtain ⟨d,E,h48new,hE,hEne,hELen,hd,hCut48⟩ := hPhase48
  have hDshape : D=d::E := by
    have hh : 14::3::D=14::3::d::E := by simpa only [hy] using h48.symm.trans h48new
    exact (List.cons.inj (List.cons.inj hh).2).2
  have hDset : D.headD 0=8 ∨ D.headD 0=17 := by
    simpa only [hDshape,List.headD_cons] using hd
  have h46actual : 11::K=sevenPhase46Residual (11::A) 1 0 := by
    simpa only [hn] using hMap46
  have hraw := phase46_eleven_aligned_source_rows O A K D hO hA hK
    hOne hAne hKne hOr hKr hAword hDword h46actual hDset
  have hAactual : (Q 46).tail.tail.headD 0=A.headD 0 := by
    obtain ⟨a,B,hAshape⟩ := List.exists_cons_of_ne_nil hAne
    simp only [h46,hAshape,List.cons_append,List.tail_cons,List.headD_cons]
  refine ⟨hKeep,?_⟩
  unfold ElevenPhase46ActualRows
  simpa only [h45,h47,h48,List.tail_cons,hAactual] using hraw.2.2.2

def NinePhase46SourceRows (o u a k r d : Nat) : Prop :=
  (o=10 ∧ u=1 ∧ a=1 ∧ k=3 ∧ r=1 ∧ d=8) ∨
  (o=15 ∧ u=0 ∧ a=10 ∧ k=3 ∧ r=1 ∧ d=8) ∨
  (o=17 ∧ u=1 ∧ a=15 ∧ k=8 ∧ r=0 ∧ d=17)

abbrev NinePhase46ActualRows (Q : Nat → List Nat) : Prop :=
  NinePhase46SourceRows ((Q 45).tail.tail.tail.headD 0)
    (exitCarry (Q 45).tail.tail.tail.tail.reverse 1)
    ((Q 46).tail.tail.headD 0) ((Q 47).tail.tail.headD 0)
    (exitCarry (Q 47).tail.tail.tail.reverse 1) ((Q 48).tail.tail.headD 0)

theorem eleven_one_nine_phase46_three_rows
    (Q : Nat → List Nat) (hNine : ElevenOneNineJoinedTrace Q) :
    (ElevenOneNineJoinedTrace Q ∧ (Q 45).tail.tail.tail.headD 0≠13) ∧
      (ElevenOneEarlierSources Q ∧ ElevenPhase46ActualRows Q) ∧
      NinePhase46ActualRows Q := by
  have hExcluded := eleven_one_nine_phase45_not_thirteen Q hNine
  have hRows := eleven_one_phase46_actual_rows Q hNine.1.2.1
  refine ⟨hExcluded,hRows,?_⟩
  have hFour := hRows.2
  unfold ElevenPhase46ActualRows ElevenPhase46SourceRows at hFour
  unfold NinePhase46ActualRows NinePhase46SourceRows
  rcases hFour with h10 | h13 | h15 | h17
  · exact Or.inl h10
  · exact False.elim (hExcluded.2 h13.1)
  · exact Or.inr (Or.inl h15)
  · exact Or.inr (Or.inr h17)

end PhaseFortyThreeSevenEightElevenOneNineOpeningRows
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineOpeningRows.eleven_phase46_source_scalar
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineOpeningRows.phase46_eleven_aligned_source_rows
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineOpeningRows.eleven_one_phase46_actual_rows
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineOpeningRows.eleven_one_nine_phase46_three_rows
