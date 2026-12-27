import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneNineSeventeen
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneSixteenPreimages

/-! The actual t9/coefficient15 arm reaches equality in the existing
phase46 upper bound. Both complete residuals and their actual common
suffixes are retained. This is a necessary source condition, not an
exclusion of this remaining arm. The source has not been compiled. -/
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
open PhaseFortyThreeSevenEightElevenOneFollowing
open PhaseFortyThreeSevenEightElevenOneThirteen
open PhaseFortyThreeSevenSixZeroLateThirteen
open PhaseFortyThreeSevenEightElevenOneNine
open PhaseFortyThreeSevenEightElevenOneNinePhaseFortySix
open PhaseFortyThreeSevenEightElevenOneNineOpeningRows
open PhaseFortyThreeSevenEightElevenOneNineSeventeen
open PhaseFortyThreeSevenEightElevenOneSixteenPreimages
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeSevenEightElevenOneNineFifteen

def NineEightPhase48SourceRows (l q s e : Nat) : Prop :=
  (l=10 ∧ q=1 ∧ s=1 ∧ e=0) ∨ (l=15 ∧ q=0 ∧ s=10 ∧ e=1)

def eighteenPhase46Tail (C : List Nat) : List Nat :=
  List.zipWith (·+·) (digits C 1++[4+exitCarry C 1])
    ((8+exitCarry C.reverse 1)::(digits C.reverse 1).reverse)

def onePhase48Tail (F : List Nat) : List Nat :=
  List.zipWith (·+·) (digits F 0++[2+exitCarry F 0])
    ((1+exitCarry F.reverse 0)::(digits F.reverse 0).reverse)

private theorem nine_eight_source_scalar
    (l q s v e : Nat) (hl : l≤18) (hq : q≤1) (hs : s≤18) (hv : v≤1)
    (hL : (l+q)/10=1) (hAligned : s=l%10+(l+q)%10)
    (he : e=(s+v)/10) (hhead : 9=s%10+(8+e)%10) :
    NineEightPhase48SourceRows l q s e := by
  have hebit : e≤1 := by omega
  have hl10 : 10≤l := by
    by_cases h : 10≤l
    · exact h
    · have hl9 : l=9 := by omega
      have hq1 : q=1 := by omega
      have hs9 : s=9 := by omega
      omega
  have hlinear : s+20=2*l+q := by omega
  by_cases he0 : e=0
  · have hs1 : s=1 := by omega
    exact Or.inl ⟨by omega,by omega,hs1,he0⟩
  · have he1 : e=1 := by omega
    have hs10 : s=10 := by omega
    exact Or.inr ⟨by omega,by omega,hs10,he1⟩

private theorem eighteen_boundary_source_scalar
    (b c : Nat) (hb : b≤18) (hc : c≤1)
    (hhead : (b+1)%10+(b+c)/10=10) : b=18 := by
  have hquot : (b+c)/10≤1 := by omega
  have hm : (b+1)%10=9 := by omega
  have hq : (b+c)/10=1 := by omega
  omega

private theorem boundary_carry_arithmetic (c : Nat) (hc : c≤1) :
    (18+c)/10=1 ∧ (18+c)%10=8+c ∧
      (1+c)/10=0 ∧ (1+c)%10=1+c := by
  exact ⟨by omega,by omega,by omega,by omega⟩

private theorem aligned_eighteen_zero_source
    (p u : Nat) (hp : p≤18) (hu : u≤1) (hPr : (p+u)/10=0)
    (hhead : 18=(p+1)%10+(p+u)%10) : p=8 ∧ u=1 := by
  have hsmall : p+u<10 := by omega
  by_cases hp9 : p=9
  · have hu0 : u=0 := by omega
    omega
  · have hp8 : p≤8 := by omega
    constructor <;> omega

private theorem phase46_fifteen_selected
    (o u a k r d : Nat) (hrows : ElevenPhase46SourceRows o u a k r d)
    (ho : o=15) : u=0 ∧ a=10 ∧ k=3 ∧ r=1 ∧ d=8 := by
  rcases hrows with h10 | h13 | h15 | h17
  · exact False.elim ((by decide : (10:Nat)≠15) (h10.1.symm.trans ho))
  · exact False.elim ((by decide : (13:Nat)≠15) (h13.1.symm.trans ho))
  · exact h15.2
  · exact False.elim ((by decide : (17:Nat)≠15) (h17.1.symm.trans ho))

/-- Only the target9 equation is used. Its terminal4 and the complete
actual alignment remain in the conclusion. -/
theorem phase48_eight_nine_aligned_source_rows
    (L E R : List Nat) (hL : bounded L) (hE : bounded E) (hEne : E≠[])
    (hLr : exitCarry L.reverse 1=1) (hEword : E=aligned L 0 1)
    (hmap : eightElevenPhase48Tail 8 E=(9::R)++[4]) :
    E=aligned L 0 1 ∧ eightElevenPhase48Tail 8 E=(9::R)++[4] ∧
      NineEightPhase48SourceRows (L.headD 0) (exitCarry L.tail.reverse 1)
        (E.headD 0) (exitCarry E.reverse 0) := by
  have hLne : L≠[] := by
    intro hn
    apply hEne
    simpa only [hn,aligned,digits,List.reverse_nil,List.zipWith_nil_left] using hEword
  obtain ⟨l,J,hLshape⟩ := List.exists_cons_of_ne_nil hLne
  obtain ⟨s,F,hEshape⟩ := List.exists_cons_of_ne_nil hEne
  have hl : L.headD 0≤18 := by
    have hh : l≤18 := hL l (by rw [hLshape]; exact List.mem_cons_self)
    simpa only [hLshape,List.headD_cons] using hh
  have hs : E.headD 0≤18 := by
    have hh : s≤18 := hE s (by rw [hEshape]; exact List.mem_cons_self)
    simpa only [hEshape,List.headD_cons] using hh
  have hq := ffba_seven_even_tail_bound L 1 hL (by decide)
  have hv := ffba_seven_even_tail_bound E 0 hE (by decide)
  have hLquot : (L.headD 0+exitCarry L.tail.reverse 1)/10=1 :=
    (ffba_seven_even_reverse_head L 1 hLne).symm.trans hLr
  have hAligned : E.headD 0=L.headD 0%10+
      (L.headD 0+exitCarry L.tail.reverse 1)%10 := by
    simpa only [Nat.add_zero] using ffba_seven_even_aligned_head L E 0 1 hLne hEword
  have hEr := ffba_seven_even_reverse_head E 0 hEne
  have hfirst := ffba_seven_even_padded_head E (9::R) (8/10) 0
    ((8+exitCarry E.reverse 0)%10) (2+exitCarry E (8/10)) 4
    hEne (by intro hn; cases hn) hmap
  have hhead : 9=E.headD 0%10+(8+exitCarry E.reverse 0)%10 := by
    simpa only [List.headD_cons,Nat.reduceDiv,Nat.add_zero] using hfirst.symm
  have hRows := nine_eight_source_scalar (L.headD 0) (exitCarry L.tail.reverse 1)
    (E.headD 0) (exitCarry E.tail.reverse 0) (exitCarry E.reverse 0)
    hl hq hs hv hLquot hAligned hEr hhead
  exact ⟨hEword,hmap,hRows⟩

theorem phase46_eighteen_complete_factor (C : List Nat) (hC : bounded C) :
    tenPhase46Tail (18::C)=10::eighteenPhase46Tail C := by
  have hc : exitCarry C.reverse 1≤1 := exit_bound C.reverse 1 (by decide)
    (fun x hx => hC x (List.mem_reverse.mp hx))
  have hs := boundary_carry_arithmetic (exitCarry C.reverse 1) hc
  have hr : exitCarry (18::C).reverse 1=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hs.1
  unfold tenPhase46Tail eighteenPhase46Tail
  rw [hr,ffba_seven_six_zero_reverse_digits_cons 18 C 1]
  simp only [digits,exitCarry,List.cons_append,List.zipWith_cons_cons,hs.2.1,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.zero_add,Nat.add_zero]

theorem phase48_eight_one_complete_factor (F : List Nat) (hF : bounded F) :
    eightElevenPhase48Tail 8 (1::F)=9::onePhase48Tail F := by
  have hc : exitCarry F.reverse 0≤1 := exit_bound F.reverse 0 (by decide)
    (fun x hx => hF x (List.mem_reverse.mp hx))
  have hs := boundary_carry_arithmetic (exitCarry F.reverse 0) hc
  have hr : exitCarry (1::F).reverse 0=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hs.2.2.1
  unfold eightElevenPhase48Tail onePhase48Tail
  rw [hr,ffba_seven_six_zero_reverse_digits_cons 1 F 0]
  simp only [digits,exitCarry,List.cons_append,List.zipWith_cons_cons,hs.2.2.2,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.zero_add,Nat.add_zero]

abbrev FifteenBoundarySources (B L E R : List Nat) : Prop :=
  L=tenPhase46Tail B ∧ E=aligned L 0 1 ∧
    eightElevenPhase48Tail 8 E=(9::R)++[4] ∧
    ∃ C J F : List Nat,
      B=18::C ∧ L=10::J ∧ E=1::F ∧
      bounded C ∧ bounded J ∧ bounded F ∧
      exitCarry J.reverse 1=1 ∧ exitCarry E.reverse 0=0 ∧
      F=aligned J 1 1 ∧ J=eighteenPhase46Tail C ∧ onePhase48Tail F=R++[4]

/-- Equality in the existing upper10 fixes the full source prefix18.
Empty B contributes[6] and is excluded before a source head is read. -/
theorem phase46_ten_phase48_nine_boundary
    (B L E R : List Nat) (hB : bounded B) (hL : bounded L) (hE : bounded E)
    (hEne : E≠[]) (hLr : exitCarry L.reverse 1=1)
    (hLmap : L=tenPhase46Tail B) (hEword : E=aligned L 0 1)
    (h48 : eightElevenPhase48Tail 8 E=(9::R)++[4]) :
    FifteenBoundarySources B L E R := by
  have hRows := (phase48_eight_nine_aligned_source_rows L E R hL hE hEne hLr hEword h48).2.2
  have hUpper := ten_phase46_tail_head_upper B L hB hLmap
  have hTen : L.headD 0=10 ∧ exitCarry L.tail.reverse 1=1 ∧
      E.headD 0=1 ∧ exitCarry E.reverse 0=0 := by
    rcases hRows with h10 | h15
    · exact h10
    · have hbad : (15:Nat)≤10 := by simpa only [h15.1] using hUpper
      exact False.elim ((by decide : ¬((15:Nat)≤10)) hbad)
  have hBne : B≠[] := by
    intro hn
    have hL6 : L=[6] := by
      simpa only [hn,tenPhase46Tail,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        Nat.reduceAdd] using hLmap
    have hbad : (6:Nat)=10 := by simpa only [hL6,List.headD_cons] using hTen.1
    exact (by decide : (6:Nat)≠10) hbad
  obtain ⟨b,C,hBcons⟩ := List.exists_cons_of_ne_nil hBne
  have hb : b≤18 := hB b (by rw [hBcons]; exact List.mem_cons_self)
  have hC : bounded C := by
    intro x hx
    apply hB x
    rw [hBcons]
    exact List.mem_cons_of_mem b hx
  have hc : exitCarry C.reverse 1≤1 := exit_bound C.reverse 1 (by decide)
    (fun x hx => hC x (List.mem_reverse.mp hx))
  have hfirst : L.headD 0=(b+1)%10+(b+exitCarry C.reverse 1)/10 := by
    have hh := congrArg (fun S : List Nat => S.headD 0) hLmap
    simpa only [hBcons,tenPhase46Tail,digits,List.cons_append,List.zipWith_cons_cons,
      List.headD_cons,List.reverse_cons,exit_append,exitCarry] using hh
  have hb18 := eighteen_boundary_source_scalar b (exitCarry C.reverse 1) hb hc
    (hfirst.symm.trans hTen.1)
  have hB18 : B=18::C := by simpa only [hb18] using hBcons
  have hLne : L≠[] := by
    intro hn
    have hbad : (0:Nat)=10 := by simpa only [hn,List.headD_nil] using hTen.1
    exact (by decide : (0:Nat)≠10) hbad
  obtain ⟨l,J,hLcons⟩ := List.exists_cons_of_ne_nil hLne
  have hl10 : l=10 := by simpa only [hLcons,List.headD_cons] using hTen.1
  have hL10 : L=10::J := by simpa only [hl10] using hLcons
  have hJ : bounded J := by
    intro x hx
    apply hL x
    rw [hL10]
    exact List.mem_cons_of_mem 10 hx
  have hJr : exitCarry J.reverse 1=1 := by
    simpa only [hL10,List.tail_cons] using hTen.2.1
  let F := aligned J 1 1
  have hE1 : E=1::F := by
    have hh : E=aligned (10::J) 0 1 := by simpa only [hL10] using hEword
    have hs := hh.trans (aligned_cons 10 J 0 1)
    simpa only [F,hJr,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hs
  have hF : bounded F := by
    intro x hx
    apply hE x
    rw [hE1]
    exact List.mem_cons_of_mem 1 hx
  have hJword : J=eighteenPhase46Tail C := by
    have hh : 10::J=tenPhase46Tail (18::C) := by simpa only [hL10,hB18] using hLmap
    rw [phase46_eighteen_complete_factor C hC] at hh
    exact (List.cons.inj hh).2
  have hFmap : onePhase48Tail F=R++[4] := by
    have hh : eightElevenPhase48Tail 8 (1::F)=(9::R)++[4] := by
      simpa only [hE1] using h48
    rw [phase48_eight_one_complete_factor F hF] at hh
    have hcat : 9::onePhase48Tail F=9::(R++[4]) := by
      simpa only [List.cons_append] using hh
    exact (List.cons.inj hcat).2
  exact ⟨hLmap,hEword,h48,C,J,F,hB18,hL10,hE1,hC,hJ,hF,hJr,
    hTen.2.2.2,rfl,hJword,hFmap⟩

abbrev NineFifteenBoundaryTrace (Q : Nat → List Nat) : Prop :=
  ∃ T C J F R : List Nat,
    Q 45=8::9::5::15::8::T ∧ Q 46=(18::11::10::18::C)++[14] ∧
    Q 47=16::11::3::10::J ∧ Q 48=14::3::8::1::F ∧ Q 49=7::8::11::9::R ∧
    bounded T ∧ bounded C ∧ bounded J ∧ bounded F ∧ bounded R ∧
    T≠[] ∧ R≠[] ∧ C=aligned T 0 1 ∧ F=aligned J 1 1 ∧
    exitCarry T 0=1 ∧ exitCarry T.reverse 1=1 ∧
    exitCarry J 1=1 ∧ exitCarry J.reverse 1=1 ∧
    exitCarry R 1=0 ∧ exitCarry R.reverse 0=1 ∧
    J=eighteenPhase46Tail C ∧ onePhase48Tail F=R++[4] ∧
    FifteenBoundarySources (18::C) (10::J) (1::F) R

/-- The complete actual words retain the phase46 border14, the phase48
terminal4 and the entire inherited later terminal16/10 producers. -/
theorem eleven_one_nine_phase45_fifteen_boundary
    (Q : Nat → List Nat) (hKeep : ElevenOneNineJoinedTrace Q)
    (hFifteen : (Q 45).tail.tail.tail.headD 0=15) :
    (((ElevenOneNineJoinedTrace Q ∧ (Q 45).tail.tail.tail.headD 0≠13) ∧
      (ElevenOneEarlierSources Q ∧ ElevenPhase46ActualRows Q) ∧
      NinePhase46ActualRows Q) ∧
      (Q 45).tail.tail.tail.headD 0≠17 ∧ NinePhase46TwoActualRows Q) ∧
      NineFifteenBoundaryTrace Q := by
  have hPrior := eleven_one_nine_phase46_two_rows Q hKeep
  have hEarlier : ElevenOneEarlierSources Q := hKeep.1.2.1
  have hEven : SevenEvenOpeningTrace Q := hEarlier.2.1
  have hEight : SevenEightOpeningFacts Q := hEarlier.2.2.1
  have hPhase48 : SevenEightElevenPhase48Trace Q := hEarlier.2.2.2
  obtain ⟨Ri,Di,Ci,Fi,Hi,hQ49,hQ50,hQ51,hQ52,hQ53,hDiword,hFiword,
    hRi,hDi,hCi,hFi,hHi,hRine,hDine,hCine,hFine,hHine,hRif,hRir,
    hCif,hCir,hHif,hHir,hDiRi,hCiDi,hFiCi,hHiFi,hMap50,hTail50,hMap52,hTail52⟩ := hKeep.2.2
  obtain ⟨w,q,n,r,y,e,h,O,A,K,D,R0,
    h45,h46,h47,h48,h49,hO,hA,hK,hD,hR0,hOne,hAne,hKne,hDne,hR0ne,
    hqdef,hrdef,hedef,hqb,hrb,heb,hOf,hKf,hR0f,hAword,hDword,
    hMap46,hMap48,hAO,hKO,hDK,hRK,hrows⟩ := hEven
  obtain ⟨hw5,hLset,hM9,hMr0,hPr1,hn46,hn47,hKr0,hy3,hYr0,hRr⟩ := hEight
  have hw : w=5 := by simpa only [h45,List.tail_cons,List.headD_cons] using hw5
  have hn : n=11 := by simpa only [h47,List.tail_cons,List.headD_cons] using hn47
  have hy : y=3 := by simpa only [h48,List.tail_cons,List.headD_cons] using hy3
  have hOr : exitCarry O.reverse 1=1 := by simpa only [h45,List.tail_cons] using hPr1
  have hKr : exitCarry K.reverse 1=0 := by simpa only [h47,List.tail_cons] using hKr0
  have hO15 : O.headD 0=15 := by simpa only [h45,List.tail_cons] using hFifteen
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
  obtain ⟨hU0,hA10,hK3,hKtail1,hD8⟩ := phase46_fifteen_selected
    (O.headD 0) (exitCarry O.tail.reverse 1) (A.headD 0) (K.headD 0)
    (exitCarry K.tail.reverse 1) (D.headD 0) hraw.2.2.2 hO15
  have hd8 : d=8 := by simpa only [hDshape,List.headD_cons] using hD8
  have hD8shape : D=8::E := by simpa only [hd8] using hDshape
  obtain ⟨o,P,hOcons⟩ := List.exists_cons_of_ne_nil hOne
  have ho15 : o=15 := by simpa only [hOcons,List.headD_cons] using hO15
  have hOshape : O=15::P := by simpa only [ho15] using hOcons
  have hP : bounded P := by
    intro x hx
    apply hO x
    rw [hOshape]
    exact List.mem_cons_of_mem 15 hx
  have hP0 : exitCarry P.reverse 1=0 := by
    simpa only [hOshape,List.tail_cons] using hU0
  obtain ⟨a,B,hAcons⟩ := List.exists_cons_of_ne_nil hAne
  have ha10 : a=10 := by simpa only [hAcons,List.headD_cons] using hA10
  have hAshape : A=10::B := by simpa only [ha10] using hAcons
  have hB : bounded B := by
    intro x hx
    apply hA x
    rw [hAshape]
    exact List.mem_cons_of_mem 10 hx
  obtain ⟨k,L,hKcons⟩ := List.exists_cons_of_ne_nil hKne
  have hk3 : k=3 := by simpa only [hKcons,List.headD_cons] using hK3
  have hKshape : K=3::L := by simpa only [hk3] using hKcons
  have hL : bounded L := by
    intro x hx
    apply hK x
    rw [hKshape]
    exact List.mem_cons_of_mem 3 hx
  have hLr : exitCarry L.reverse 1=1 := by
    simpa only [hKshape,List.tail_cons] using hKtail1
  have hEword : E=aligned L 0 1 := by
    have hh : D=aligned (3::L) 1 1 := by simpa only [hKshape] using hDword
    have hs := hh.trans (aligned_cons 3 L 1 1)
    have hDfull : D=8::aligned L 0 1 := by
      simpa only [hLr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hs
    exact (List.cons.inj (hD8shape.symm.trans hDfull)).2
  have hKmap : K=elevenPhase46Tail A :=
    (List.cons.inj (h46actual.trans (phase46_eleven_complete_factor A hA))).2
  have hLmap : L=tenPhase46Tail B := by
    have hh : 3::L=elevenPhase46Tail (10::B) := by
      simpa only [hKshape,hAshape] using hKmap
    rw [phase46_ten_complete_factor B hB] at hh
    exact (List.cons.inj hh).2
  have h48actual : eightElevenPhase48Tail 8 E=(9::Ri)++[4] := by
    simpa only [hd8,hQ49,List.tail_cons] using hCut48
  have hBoundary := phase46_ten_phase48_nine_boundary B L E Ri hB hL hE hEne
    hLr hLmap hEword h48actual
  obtain ⟨C,J,F,hB18,hL10,hE1,hC,hJ,hF,hJr,hEr0,hFword,hJword,hFmap⟩ := hBoundary.2.2.2
  have hBword : B=aligned P 1 1 := by
    have hh : A=aligned (15::P) 0 1 := by simpa only [hOshape] using hAword
    have hs := hh.trans (aligned_cons 15 P 0 1)
    have hAfull : A=10::aligned P 1 1 := by
      simpa only [hP0,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hs
    exact (List.cons.inj (hAshape.symm.trans hAfull)).2
  have hPne : P≠[] := by
    intro hn
    have hBnil : B=[] := by
      simpa only [hn,aligned,digits,List.reverse_nil,List.zipWith_nil_left] using hBword
    have hbad : (18::C)=[] := hB18.symm.trans hBnil
    cases hbad
  obtain ⟨p,T,hPcons⟩ := List.exists_cons_of_ne_nil hPne
  have hp : p≤18 := hP p (by rw [hPcons]; exact List.mem_cons_self)
  have hT : bounded T := by
    intro x hx
    apply hP x
    rw [hPcons]
    exact List.mem_cons_of_mem p hx
  have hu : exitCarry T.reverse 1≤1 := exit_bound T.reverse 1 (by decide)
    (fun x hx => hT x (List.mem_reverse.mp hx))
  have hPquot : (p+exitCarry T.reverse 1)/10=0 := by
    simpa only [hPcons,List.reverse_cons,exit_append,exitCarry] using hP0
  have hBhead : 18=(p+1)%10+(p+exitCarry T.reverse 1)%10 := by
    have hh := ffba_seven_even_aligned_head P B 1 1 hPne hBword
    simpa only [hB18,hPcons,List.headD_cons,List.tail_cons] using hh
  obtain ⟨hp8,hTr⟩ := aligned_eighteen_zero_source p (exitCarry T.reverse 1) hp hu hPquot hBhead
  have hP8 : P=8::T := by simpa only [hp8] using hPcons
  have hCword : C=aligned T 0 1 := by
    have hh : B=aligned (8::T) 1 1 := by simpa only [hP8] using hBword
    have hs := hh.trans (aligned_cons 8 T 1 1)
    have hBfull : B=18::aligned T 0 1 := by
      simpa only [hTr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hs
    exact (List.cons.inj (hB18.symm.trans hBfull)).2
  have hTf : exitCarry T 0=1 := by
    simpa only [hOshape,hP8,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hOf
  have hTne : T≠[] := by
    intro hn
    have hbad : (0:Nat)=1 := by simpa only [hn,exitCarry] using hTf
    exact Nat.zero_ne_one hbad
  have hJf : exitCarry J 1=1 := by
    simpa only [hKshape,hL10,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hKf
  have hBoundaryActual : FifteenBoundarySources (18::C) (10::J) (1::F) Ri := by
    simpa only [hB18,hL10,hE1] using hBoundary
  refine ⟨hPrior,T,C,J,F,Ri,?_,?_,?_,?_,hQ49,hT,hC,hJ,hF,hRi,
    hTne,hRine,hCword,hFword,hTf,hTr,hJf,hJr,hRif,hRir,hJword,hFmap,hBoundaryActual⟩
  · simpa only [hw,hOshape,hP8] using h45
  · simpa only [hn,hAshape,hB18] using h46
  · simpa only [hn,hKshape,hL10] using h47
  · simpa only [hy,hD8shape,hE1] using h48

theorem returning_phase43_seven_eight_eleven_one_nine_phase46_two_rows_fifteen_boundary
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (  (  (  (  ((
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
      (Q 49).tail.tail.tail.headD 0=9 → ElevenOneNineJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      ElevenOneNineJoinedTrace Q ∧ (Q 45).tail.tail.tail.headD 0≠13)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      ((ElevenOneNineJoinedTrace Q ∧ (Q 45).tail.tail.tail.headD 0≠13) ∧
          (ElevenOneEarlierSources Q ∧ ElevenPhase46ActualRows Q) ∧
          NinePhase46ActualRows Q) ∧
          (Q 45).tail.tail.tail.headD 0≠17 ∧ NinePhase46TwoActualRows Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
    (((ElevenOneNineJoinedTrace Q ∧ (Q 45).tail.tail.tail.headD 0≠13) ∧
      (ElevenOneEarlierSources Q ∧ ElevenPhase46ActualRows Q) ∧
      NinePhase46ActualRows Q) ∧
      (Q 45).tail.tail.tail.headD 0≠17 ∧ NinePhase46TwoActualRows Q) ∧
      NineFifteenBoundaryTrace Q) := by
  have hKeep := returning_phase43_seven_eight_eleven_one_nine_phase46_two_rows Q h hsix hp hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone ht9 h15
  exact eleven_one_nine_phase45_fifteen_boundary Q ((hKeep.2 h11 hone ht9).1.1.1) h15

theorem returning_phase12_two_second9_seven_eight_eleven_one_nine_phase46_two_rows_fifteen_boundary
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (  (  (  (  ((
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
      (Q 49).tail.tail.tail.headD 0=9 → ElevenOneNineJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      ElevenOneNineJoinedTrace Q ∧ (Q 45).tail.tail.tail.headD 0≠13)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      ((ElevenOneNineJoinedTrace Q ∧ (Q 45).tail.tail.tail.headD 0≠13) ∧
          (ElevenOneEarlierSources Q ∧ ElevenPhase46ActualRows Q) ∧
          NinePhase46ActualRows Q) ∧
          (Q 45).tail.tail.tail.headD 0≠17 ∧ NinePhase46TwoActualRows Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
    (((ElevenOneNineJoinedTrace Q ∧ (Q 45).tail.tail.tail.headD 0≠13) ∧
      (ElevenOneEarlierSources Q ∧ ElevenPhase46ActualRows Q) ∧
      NinePhase46ActualRows Q) ∧
      (Q 45).tail.tail.tail.headD 0≠17 ∧ NinePhase46TwoActualRows Q) ∧
      NineFifteenBoundaryTrace Q) := by
  have hKeep := returning_phase12_two_second9_seven_eight_eleven_one_nine_phase46_two_rows Q h P hrow12 h9 hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone ht9 h15
  exact eleven_one_nine_phase45_fifteen_boundary Q ((hKeep.2 h11 hone ht9).1.1.1) h15

end PhaseFortyThreeSevenEightElevenOneNineFifteen
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineFifteen.phase48_eight_nine_aligned_source_rows
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineFifteen.phase46_eighteen_complete_factor
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineFifteen.phase48_eight_one_complete_factor
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineFifteen.phase46_ten_phase48_nine_boundary
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineFifteen.eleven_one_nine_phase45_fifteen_boundary



#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineFifteen.returning_phase43_seven_eight_eleven_one_nine_phase46_two_rows_fifteen_boundary
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineFifteen.returning_phase12_two_second9_seven_eight_eleven_one_nine_phase46_two_rows_fifteen_boundary
