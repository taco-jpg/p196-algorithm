import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneTenPreimages
import P196.UniformCapLeftTailDynamics.DomainCertificate

/-! Complete actual t10/fourth10 boundary. Source-only until native validation.
The reflected zero remains at the front of the padded phase46 map. -/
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


open PhaseFortyThreeSevenEightElevenOneTenPreimages
namespace PhaseFortyThreeSevenEightElevenOneTenTen

def ninePhase46Tail (C : List Nat) : List Nat :=
  List.zipWith (·+·) (digits C 0++[4+exitCarry C 0])
    (0::(digits C.reverse 1).reverse)

def twoPhase48Tail (F : List Nat) : List Nat :=
  List.zipWith (·+·) (digits F 0++[2+exitCarry F 0])
    ((2+exitCarry F.reverse 0)::(digits F.reverse 0).reverse)

private theorem nine_boundary_source_scalar (b c : Nat)
    (hb : b≤18) (hc : c≤1)
    (hhead : b%10+1+(b+c)/10=11) : b=9 ∧ c=1 := by
  have hquot : (b+c)/10≤1 := by omega
  have hm : b%10<10 := Nat.mod_lt _ (by decide)
  have hm9 : b%10=9 := by omega
  have hq1 : (b+c)/10=1 := by omega
  constructor <;> omega

private theorem aligned_nine_one_source (p u : Nat)
    (hp : p≤18) (hu : u≤1) (hPr : (p+u)/10=1)
    (hhead : 9=(p+1)%10+(p+u)%10) : p=14 ∧ u=0 := by
  have hpge : 10≤p := by
    by_cases hh : 10≤p
    · exact hh
    · have hp9 : p=9 := by omega
      have hu1 : u=1 := by omega
      simp only [hp9,hu1,Nat.reduceAdd,Nat.reduceMod] at hhead
      omega
  have hm0 : (p+1)%10=p-9 := by omega
  have hm1 : (p+u)%10=p+u-10 := by omega
  constructor <;> omega

private theorem phase46_ten_selected (o u a k r d : Nat)
    (hrows : ElevenPhase46SourceRows o u a k r d) (ho : o=10) :
    u=1 ∧ a=1 ∧ k=3 ∧ r=1 ∧ d=8 := by
  rcases hrows with h10 | h13 | h15 | h17
  · exact h10.2
  · exact False.elim ((by decide : (13:Nat)≠10) (h13.1.symm.trans ho))
  · exact False.elim ((by decide : (15:Nat)≠10) (h15.1.symm.trans ho))
  · exact False.elim ((by decide : (17:Nat)≠10) (h17.1.symm.trans ho))

/-- The reflected zero remains a leading coefficient of the complete residual. -/
theorem phase46_nine_complete_factor (C : List Nat)
    (hCr : exitCarry C.reverse 1=1) :
    onePhase46Tail (9::C)=11::ninePhase46Tail C := by
  have hr : exitCarry (9::C).reverse 1=1 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hCr,Nat.reduceAdd,Nat.reduceDiv]
  unfold onePhase46Tail ninePhase46Tail
  rw [hr,ffba_seven_six_zero_reverse_digits_cons 9 C 1]
  simp only [digits,exitCarry,List.cons_append,List.zipWith_cons_cons,hCr,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.zero_add,Nat.add_zero]

/-- Both true phase48 inlets remain zero after the actual head2. -/
theorem phase48_eight_two_complete_factor (F : List Nat) (hF : bounded F) :
    eightElevenPhase48Tail 8 (2::F)=10::twoPhase48Tail F := by
  have hc : exitCarry F.reverse 0≤1 := exit_bound F.reverse 0 (by decide)
    (fun x hx => hF x (List.mem_reverse.mp hx))
  have hq : (2+exitCarry F.reverse 0)/10=0 := by omega
  have hm : (2+exitCarry F.reverse 0)%10=2+exitCarry F.reverse 0 := by omega
  have hr : exitCarry (2::F).reverse 0=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hq
  unfold eightElevenPhase48Tail twoPhase48Tail
  rw [hr,ffba_seven_six_zero_reverse_digits_cons 2 F 0]
  simp only [digits,exitCarry,List.cons_append,List.zipWith_cons_cons,hm,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.zero_add,Nat.add_zero]

abbrev TenTenBoundarySources (B L U S : List Nat) : Prop :=
  L=onePhase46Tail B ∧ U=aligned L 0 1 ∧
    eightElevenPhase48Tail 8 U=(10::S)++[4] ∧
    ∃ C J F : List Nat,
      B=9::C ∧ L=11::J ∧ U=2::F ∧
      bounded C ∧ bounded J ∧ bounded F ∧
      exitCarry C.reverse 1=1 ∧ exitCarry J.reverse 1=0 ∧
      exitCarry U.reverse 0=0 ∧ F=aligned J 1 1 ∧
      J=ninePhase46Tail C ∧ twoPhase48Tail F=S++[4]

/-- Equality in upper11 fixes the actual B.head9 and its reflected carry.
The entire padded residual, including its leading zero, remains attached. -/
theorem phase46_one_phase48_ten_boundary
    (B L U S : List Nat) (hB : bounded B) (hL : bounded L) (hU : bounded U)
    (hUne : U≠[]) (hLr : exitCarry L.reverse 1=1)
    (hLmap : L=onePhase46Tail B) (hUword : U=aligned L 0 1)
    (h48 : eightElevenPhase48Tail 8 U=(10::S)++[4]) :
    TenTenBoundarySources B L U S := by
  have hLne : L≠[] := by
    intro hn
    apply hUne
    simpa only [hn,N152CarrySeparation.NeutralRunInverse.aligned,digits,List.reverse_nil,List.zipWith_nil_left] using hUword
  have hRows := (phase48_ten_aligned_source_rows L U S 8 hL hU hLne hUne
    hUword (Or.inl ⟨rfl,hLr⟩) h48).2.2
  have hUpper := one_phase46_tail_head_upper B L hB hLmap
  have hEleven : L.headD 0=11 ∧ exitCarry L.tail.reverse 1=0 ∧ U.headD 0=2 := by
    rcases hRows with h8 | h17
    · rcases h8.2.2 with h11 | h15
      · exact h11
      · have hbad : (15:Nat)≤11 := by simpa only [h15.1] using hUpper
        exact False.elim ((by decide : ¬((15:Nat)≤11)) hbad)
    · exact False.elim ((by decide : (8:Nat)≠17) h17.1)
  have hBne : B≠[] := by
    intro hn
    have hL6 : L=[6] := by
      simpa only [hn,onePhase46Tail,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        Nat.reduceAdd] using hLmap
    have hbad : (6:Nat)=11 := by simpa only [hL6,List.headD_cons] using hEleven.1
    exact (by decide : (6:Nat)≠11) hbad
  obtain ⟨b,C,hBcons⟩ := List.exists_cons_of_ne_nil hBne
  have hb : b≤18 := hB b (by rw [hBcons]; exact List.mem_cons_self)
  have hC : bounded C := by
    intro x hx
    apply hB x
    rw [hBcons]
    exact List.mem_cons_of_mem b hx
  have hc : exitCarry C.reverse 1≤1 := exit_bound C.reverse 1 (by decide)
    (fun x hx => hC x (List.mem_reverse.mp hx))
  have hfirst : L.headD 0=b%10+1+(b+exitCarry C.reverse 1)/10 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hLmap
    simpa only [hBcons,onePhase46Tail,digits,List.cons_append,List.zipWith_cons_cons,
      List.headD_cons,List.reverse_cons,exit_append,exitCarry,Nat.add_zero,Nat.add_assoc] using hh
  obtain ⟨hb9,hCr⟩ := nine_boundary_source_scalar b (exitCarry C.reverse 1) hb hc
    (hfirst.symm.trans hEleven.1)
  have hB9 : B=9::C := by simpa only [hb9] using hBcons
  obtain ⟨l,J,hLcons⟩ := List.exists_cons_of_ne_nil hLne
  have hl11 : l=11 := by simpa only [hLcons,List.headD_cons] using hEleven.1
  have hL11 : L=11::J := by simpa only [hl11] using hLcons
  have hJ : bounded J := by
    intro x hx
    apply hL x
    rw [hL11]
    exact List.mem_cons_of_mem 11 hx
  have hJr : exitCarry J.reverse 1=0 := by
    simpa only [hL11,List.tail_cons] using hEleven.2.1
  let F := aligned J 1 1
  have hU2 : U=2::F := by
    have hh : U=aligned (11::J) 0 1 := by simpa only [hL11] using hUword
    have hs := hh.trans (aligned_cons 11 J 0 1)
    simpa only [F,hJr,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hs
  have hF : bounded F := by
    intro x hx
    apply hU x
    rw [hU2]
    exact List.mem_cons_of_mem 2 hx
  have hUr : exitCarry U.reverse 0=0 := by
    have hf : exitCarry F.reverse 0≤1 := exit_bound F.reverse 0 (by decide)
      (fun x hx => hF x (List.mem_reverse.mp hx))
    have hz : (2+exitCarry F.reverse 0)/10=0 := by omega
    simpa only [hU2,List.reverse_cons,exit_append,exitCarry] using hz
  have hJword : J=ninePhase46Tail C := by
    have hh : 11::J=onePhase46Tail (9::C) := by simpa only [hL11,hB9] using hLmap
    rw [phase46_nine_complete_factor C hCr] at hh
    exact (List.cons.inj hh).2
  have hFmap : twoPhase48Tail F=S++[4] := by
    have hh : eightElevenPhase48Tail 8 (2::F)=(10::S)++[4] := by
      simpa only [hU2] using h48
    rw [phase48_eight_two_complete_factor F hF] at hh
    have hcat : 10::twoPhase48Tail F=10::(S++[4]) := by
      simpa only [List.cons_append] using hh
    exact (List.cons.inj hcat).2
  exact ⟨hLmap,hUword,h48,C,J,F,hB9,hL11,hU2,hC,hJ,hF,hCr,hJr,hUr,rfl,hJword,hFmap⟩

abbrev TenTenBoundaryTrace (Q : Nat → List Nat) : Prop :=
  ∃ V C J F S : List Nat,
    Q 45=8::9::5::10::14::V ∧ Q 46=(18::11::1::9::C)++[14] ∧
    Q 47=16::11::3::11::J ∧ Q 48=14::3::8::2::F ∧ Q 49=7::8::11::10::S ∧
    bounded V ∧ bounded C ∧ bounded J ∧ bounded F ∧ bounded S ∧
    V≠[] ∧ S≠[] ∧ C=aligned V 1 1 ∧ F=aligned J 1 1 ∧
    exitCarry V 1=1 ∧ exitCarry V.reverse 1=0 ∧ exitCarry C.reverse 1=1 ∧
    exitCarry J 1=1 ∧ exitCarry J.reverse 1=0 ∧ exitCarry S 1=0 ∧
    J=ninePhase46Tail C ∧ twoPhase48Tail F=S++[4] ∧
    TenTenBoundarySources (9::C) (11::J) (2::F) S


/-- The whole earlier and later producers remain. The actual fourth10 arm
fixes fifth14 and the correlated zero-padded phase46 residual. -/
theorem eleven_one_ten_phase45_ten_boundary
    (Q : Nat → List Nat) (hKeep : ElevenOneTenPhase46JoinedTrace Q)
    (hTen : (Q 45).tail.tail.tail.headD 0=10) :
    ElevenOneTenPhase46JoinedTrace Q ∧ TenTenBoundaryTrace Q := by
  have hEarlier : ElevenOneEarlierSources Q := hKeep.1.1.2.1
  have hEven : SevenEvenOpeningTrace Q := hEarlier.2.1
  have hEight : SevenEightOpeningFacts Q := hEarlier.2.2.1
  have hPhase48 : SevenEightElevenPhase48Trace Q := hEarlier.2.2.2
  obtain ⟨c10,b10,a10,q10,g10,v10,S,D10,C10,F10,H10,
    hQ49,hQ50,hQ51,hQ52,hQ53,hD10word,hF10word,
    hS,hD10,hC10,hF10,hH10,hSne,hD10ne,hC10ne,hF10ne,hH10ne,
    hc10,hq10,hSf,hC10f,hH10f,hRows10,hD10S,hC10D10,hF10C10,hH10F10,
    hMap50,hTail50,hMap52,hTail52⟩ := hKeep.1.2.2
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
  have hO10 : O.headD 0=10 := by simpa only [h45,List.tail_cons] using hTen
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
  obtain ⟨hU1,hA1,hK3,hKtail1,hD8⟩ := phase46_ten_selected
    (O.headD 0) (exitCarry O.tail.reverse 1) (A.headD 0) (K.headD 0)
    (exitCarry K.tail.reverse 1) (D.headD 0) hraw.2.2.2 hO10
  have hd8 : d=8 := by simpa only [hDshape,List.headD_cons] using hD8
  have hD8shape : D=8::E := by simpa only [hd8] using hDshape
  obtain ⟨o,P,hOcons⟩ := List.exists_cons_of_ne_nil hOne
  have ho10 : o=10 := by simpa only [hOcons,List.headD_cons] using hO10
  have hOshape : O=10::P := by simpa only [ho10] using hOcons
  have hP : bounded P := by
    intro x hx
    apply hO x
    rw [hOshape]
    exact List.mem_cons_of_mem 10 hx
  have hP1 : exitCarry P.reverse 1=1 := by
    simpa only [hOshape,List.tail_cons] using hU1
  obtain ⟨a,B,hAcons⟩ := List.exists_cons_of_ne_nil hAne
  have ha1 : a=1 := by simpa only [hAcons,List.headD_cons] using hA1
  have hAshape : A=1::B := by simpa only [ha1] using hAcons
  have hB : bounded B := by
    intro x hx
    apply hA x
    rw [hAshape]
    exact List.mem_cons_of_mem 1 hx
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
  have hLmap : L=onePhase46Tail B := by
    have hh : 3::L=elevenPhase46Tail (1::B) := by
      simpa only [hKshape,hAshape] using hKmap
    rw [phase46_one_complete_factor B hB] at hh
    exact (List.cons.inj hh).2
  have h48actual : eightElevenPhase48Tail 8 E=(10::S)++[4] := by
    simpa only [hd8,hQ49,List.tail_cons] using hCut48
  have hBoundary := phase46_one_phase48_ten_boundary B L E S hB hL hE hEne
    hLr hLmap hEword h48actual
  obtain ⟨C,J,F,hB9,hL11,hE2,hC,hJ,hF,hCr,hJr,hEr0,hFword,hJword,hFmap⟩ :=
    hBoundary.2.2.2
  have hBword : B=aligned P 1 1 := by
    have hh : A=aligned (10::P) 0 1 := by simpa only [hOshape] using hAword
    have hs := hh.trans (aligned_cons 10 P 0 1)
    have hAfull : A=1::aligned P 1 1 := by
      simpa only [hP1,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hs
    exact (List.cons.inj (hAshape.symm.trans hAfull)).2
  have hPne : P≠[] := by
    intro hn
    have hBnil : B=[] := by
      simpa only [hn,N152CarrySeparation.NeutralRunInverse.aligned,digits,List.reverse_nil,List.zipWith_nil_left] using hBword
    have hbad : (9::C)=[] := hB9.symm.trans hBnil
    cases hbad
  obtain ⟨p,V,hPcons⟩ := List.exists_cons_of_ne_nil hPne
  have hp : p≤18 := hP p (by rw [hPcons]; exact List.mem_cons_self)
  have hV : bounded V := by
    intro x hx
    apply hP x
    rw [hPcons]
    exact List.mem_cons_of_mem p hx
  have hu : exitCarry V.reverse 1≤1 := exit_bound V.reverse 1 (by decide)
    (fun x hx => hV x (List.mem_reverse.mp hx))
  have hPquot : (p+exitCarry V.reverse 1)/10=1 := by
    simpa only [hPcons,List.reverse_cons,exit_append,exitCarry] using hP1
  have hBhead : 9=(p+1)%10+(p+exitCarry V.reverse 1)%10 := by
    have hh := ffba_seven_even_aligned_head P B 1 1 hPne hBword
    simpa only [hB9,hPcons,List.headD_cons,List.tail_cons] using hh
  obtain ⟨hp14,hVr⟩ := aligned_nine_one_source p (exitCarry V.reverse 1) hp hu hPquot hBhead
  have hP14 : P=14::V := by simpa only [hp14] using hPcons
  have hCword : C=aligned V 1 1 := by
    have hh : B=aligned (14::V) 1 1 := by simpa only [hP14] using hBword
    have hs := hh.trans (aligned_cons 14 V 1 1)
    have hBfull : B=9::aligned V 1 1 := by
      simpa only [hVr,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hs
    exact (List.cons.inj (hB9.symm.trans hBfull)).2
  have hVf : exitCarry V 1=1 := by
    simpa only [hOshape,hP14,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hOf
  have hVne : V≠[] := by
    intro hn
    have hbad : (1:Nat)=0 := by simpa only [hn,List.reverse_nil,exitCarry] using hVr
    exact Nat.one_ne_zero hbad
  have hJf : exitCarry J 1=1 := by
    simpa only [hKshape,hL11,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hKf
  have hBoundaryActual : TenTenBoundarySources (9::C) (11::J) (2::F) S := by
    simpa only [hB9,hL11,hE2] using hBoundary
  refine ⟨hKeep,V,C,J,F,S,?_,?_,?_,?_,hQ49,hV,hC,hJ,hF,hS,
    hVne,hSne,hCword,hFword,hVf,hVr,hCr,hJf,hJr,hSf,hJword,hFmap,hBoundaryActual⟩
  · simpa only [hw,hOshape,hP14] using h45
  · simpa only [hn,hAshape,hB9] using h46
  · simpa only [hn,hKshape,hL11] using h47
  · simpa only [hy,hD8shape,hE2] using h48

abbrev TenTenActualTerminals (Q : Nat → List Nat) : Prop :=
  (Q 47).getLastD 0=10 ∧ (Q 48).getLastD 0=2 ∧
    ((Q 49).getLastD 0=4 ∨ (Q 49).getLastD 0=8)

/-- Direct reuse of the accepted all-phase certificate and its exact tables. -/
theorem returning_ten_ten_terminal_domains (Q : Nat → List Nat)
    (h : ReturningLeftCap 0 Q) : TenTenActualTerminals Q := by
  have h47 := UniformCapLeftTailDomains.returning_left_domain
    (⟨0,by decide⟩ : Fin 2) Q h (⟨47,by decide⟩ : Fin 228)
  have h48 := UniformCapLeftTailDomains.returning_left_domain
    (⟨0,by decide⟩ : Fin 2) Q h (⟨48,by decide⟩ : Fin 228)
  have h49 := UniformCapLeftTailDomains.returning_left_domain
    (⟨0,by decide⟩ : Fin 2) Q h (⟨49,by decide⟩ : Fin 228)
  change (Q 47).getLastD 0∈[10] at h47
  change (Q 48).getLastD 0∈[2] at h48
  change (Q 49).getLastD 0∈[4,8] at h49
  exact ⟨by simpa only [List.mem_singleton] using h47,
    by simpa only [List.mem_singleton] using h48,
    by simpa only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] using h49⟩

theorem returning_phase43_seven_eight_eleven_one_ten_preimages_fourth_ten_boundary
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (  ((  ((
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
      ElevenOneTenPhase46JoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=10 →
      (Q 45).tail.tail.tail.headD 0=10 →
      (ElevenOneTenPhase46JoinedTrace Q ∧ TenTenBoundaryTrace Q) ∧
      TenTenActualTerminals Q) := by
  have hKeep := returning_phase43_seven_eight_eleven_one_ten_preimages Q h hsix hp hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hc1 ht10 ho10
  exact ⟨eleven_one_ten_phase45_ten_boundary Q (hKeep.2 h11 hc1 ht10) ho10,
    returning_ten_ten_terminal_domains Q h⟩

theorem returning_phase12_two_second9_seven_eight_eleven_one_ten_preimages_fourth_ten_boundary
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (  ((  ((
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
      ElevenOneTenPhase46JoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=10 →
      (Q 45).tail.tail.tail.headD 0=10 →
      (ElevenOneTenPhase46JoinedTrace Q ∧ TenTenBoundaryTrace Q) ∧
      TenTenActualTerminals Q) := by
  have hKeep := returning_phase12_two_second9_seven_eight_eleven_one_ten_preimages Q h P hrow12 h9 hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hc1 ht10 ho10
  exact ⟨eleven_one_ten_phase45_ten_boundary Q (hKeep.2 h11 hc1 ht10) ho10,
    returning_ten_ten_terminal_domains Q h⟩

end PhaseFortyThreeSevenEightElevenOneTenTen
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneTenTen.phase46_nine_complete_factor
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneTenTen.phase48_eight_two_complete_factor
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneTenTen.phase46_one_phase48_ten_boundary
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneTenTen.eleven_one_ten_phase45_ten_boundary
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneTenTen.returning_ten_ten_terminal_domains
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneTenTen.returning_phase43_seven_eight_eleven_one_ten_preimages_fourth_ten_boundary
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneTenTen.returning_phase12_two_second9_seven_eight_eleven_one_ten_preimages_fourth_ten_boundary
