import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSixZeroTrailingJoin
import Lean.PrivateName

/-! The same phase46 and phase48 right ends constrain the actual source
of the reviewed trailing join. Accepted terminal scalars are reused at
their exact inlets. No last8 or J-last16 premise is introduced silently. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenSevenEarlier
open PhaseFortyThreeSevenSevenOpeningRows PhaseFortyThreeSevenEvenOpening
open PhaseFortyThreeSevenSixRefined PhaseFortyThreeSevenSixReverseZero
open PhaseFortyThreeSevenSevenSameJ PhaseFortyThreeSevenSevenSixtySources
open PhaseFortyThreeSevenSevenSixtyRefined PhaseFortyThreeSevenSixZeroLeading
open PhaseFortyThreeSevenSixZeroTerminal PhaseFortyThreeSevenSixZeroTrailingJoin
open PhaseFortyThreeSevenPhaseFortyTwoLower PhaseTwelveTwoSecondNineContinuation
open PhaseFortyThreeTwoFiftyFive PhaseFortyThreeTwoSixty
open PhaseFortyThreeThreeTrailingSources PhaseFortyThreeThreeTrailingPairs
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeSevenSixZeroUpstreamTrailing

macro "ffba_six_zero_upstream_scalar54" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyFourTrailingRaw
    `UniformCapLeftTailDynamics.PhaseFiftyFourTrailingRaw.phase54_trailing_scalar))

macro "ffba_six_zero_upstream_scalar52" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeTrailingSources
    `UniformCapLeftTailDynamics.PhaseFortyThreeThreeTrailingSources.phase52_trailing_scalar))

/-- The actual phase46 map bounds its last output by14. The empty
source gives the singleton10 and is kept explicitly. -/
private theorem phase46_last_upper
    (A K B : List Nat) (k : Nat) (hA : bounded A)
    (h46 : sixZeroPhase46Inner A=K) (hK : K=B++[k]) : k≤14 := by
  by_cases hnil : A=[]
  · have hk10 : k=10 := by
      have hh := congrArg (fun W : List Nat => W.reverse.headD 0) h46.symm
      simpa only [hK,hnil,sixZeroPhase46Inner,digits,exitCarry,
        List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,List.cons_append,List.zipWith_cons_cons,
        List.zipWith_nil_left,List.headD_cons,Nat.reduceAdd] using hh
    omega
  · obtain ⟨C,a,hAshape⟩ := ffba_three_trailing_pairs_snoc A hnil
    have hf : exitCarry A 1≤1 := exit_bound A 1 (by decide) hA
    have hlast : 4+exitCarry A 1+(a+1)%10=k :=
      ffba_six_zero_terminal_last C B a 1 1 (4+exitCarry A 1)
        (4+exitCarry A.reverse 1) k
        (by simpa only [sixZeroPhase46Inner,hAshape,hK] using h46)
    have hm : (a+1)%10<10 := Nat.mod_lt _ (by decide)
    omega

/-- The accepted611 scalar is applied to the actual inlet1 source K.
Its upper bound14 removes only the scalar's source15 alternative. -/
private theorem phase48_last_ten
    (A K D R : List Nat) (hA : bounded A) (hK : bounded K)
    (hD : bounded D) (hKne : K≠[]) (hKf : exitCarry K 1=1)
    (hDword : D=aligned K 1 1) (h46 : sixZeroPhase46Inner A=K)
    (h48 : List.zipWith (·+·) (digits D 1++[2+exitCarry D 1])
      (0::(digits D.reverse 0).reverse)=R++[4]) :
    ∃ B C : List Nat, K=B++[10] ∧ D=C++[2] ∧
      C=aligned B 1 1 ∧ exitCarry B 1=1 ∧ exitCarry D 1=0 := by
  obtain ⟨B,s,hKshape⟩ := ffba_three_trailing_pairs_snoc K hKne
  have hs : s≤14 := phase46_last_upper A K B s hA h46 hKshape
  have hB : bounded B := by
    intro n hn
    apply hK n
    rw [hKshape]
    exact List.mem_append_left _ hn
  let C := aligned B 1 ((s+1)/10)
  let v := (s+exitCarry B 1)%10+(s+1)%10
  have hDshape : D=C++[v] := by
    have hh := hDword
    rw [hKshape] at hh
    exact hh.trans (by simpa only [C,v] using
      (ffba_three_trailing_pairs_aligned_snoc B s 1 1))
  have hC : bounded C := by
    intro n hn
    apply hD n
    rw [hDshape]
    exact List.mem_append_left _ hn
  have hv : v≤18 := by
    apply hD v
    rw [hDshape]
    exact List.mem_append_right C List.mem_cons_self
  have hc : exitCarry B 1≤1 := exit_bound B 1 (by decide) hB
  have he : exitCarry C 1≤1 := exit_bound C 1 (by decide) hC
  have hsource : (s+exitCarry B 1)/10=1 := by
    simpa only [hKshape,exit_append,exitCarry] using hKf
  have hf : exitCarry D 1=(v+exitCarry C 1)/10 := by
    simp only [hDshape,exit_append,exitCarry]
  have hterminal : 2+exitCarry D 1+v%10=4 := by
    have hh := ffba_six_zero_terminal_last C R v 1 0
      (2+exitCarry D 1) 0 4 (by simpa only [hDshape] using h48)
    simpa only [Nat.add_zero] using hh
  have hrows := ffba_six_zero_upstream_scalar54 s (exitCarry B 1) v
    (exitCarry C 1) (exitCarry D 1) 4 (by omega) hc hv he
    hsource rfl hf hterminal.symm (Or.inl rfl)
  rcases hrows with ⟨hs10,hc1,hv2,hf0,hb4⟩ |
    ⟨hs12,hc1,hv6,hf0,hb8⟩ | ⟨hs15,hc0,hv11,hf1,hb4⟩
  · refine ⟨B,C,?_,?_,?_,hc1,hf0⟩
    · simpa only [hs10] using hKshape
    · simpa only [hv2] using hDshape
    · simp only [C,hs10,Nat.reduceAdd,Nat.reduceDiv]
  · omega
  · omega

/-- The accepted626 terminal10 scalar also applies to the phase46
residual's last cell; its different leading pad remains in the map. -/
private theorem phase46_terminal_ten_sources
    (P A B : List Nat) (hP : bounded P) (hA : bounded A)
    (hPne : P≠[]) (hPf : exitCarry P 0=1)
    (hAword : A=aligned P 0 1)
    (h46 : sixZeroPhase46Inner A=B++[10]) :
    Phase52TrailingSources P A := by
  obtain ⟨H,p,hPshape⟩ := ffba_three_trailing_pairs_snoc P hPne
  have hH : bounded H := by
    intro n hn
    apply hP n
    rw [hPshape]
    exact List.mem_append_left _ hn
  have hp : p≤18 := by
    apply hP p
    rw [hPshape]
    exact List.mem_append_right H List.mem_cons_self
  let C := aligned H 0 ((p+1)/10)
  let a := (p+exitCarry H 0)%10+(p+1)%10
  have hAshape : A=C++[a] := by
    have hh := hAword
    rw [hPshape] at hh
    exact hh.trans (by simpa only [C,a] using
      (ffba_three_trailing_pairs_aligned_snoc H p 0 1))
  have hC : bounded C := by
    intro n hn
    apply hA n
    rw [hAshape]
    exact List.mem_append_left _ hn
  have ha : a≤18 := by
    apply hA a
    rw [hAshape]
    exact List.mem_append_right C List.mem_cons_self
  have hc : exitCarry H 0≤1 := exit_bound H 0 (by decide) hH
  have he : exitCarry C 1≤1 := exit_bound C 1 (by decide) hC
  have hsource : (p+exitCarry H 0)/10=1 := by
    simpa only [hPshape,exit_append,exitCarry] using hPf
  have hf : exitCarry A 1=(a+exitCarry C 1)/10 := by
    simp only [hAshape,exit_append,exitCarry]
  have hterminal : 4+exitCarry A 1+(a+1)%10=10 :=
    ffba_six_zero_terminal_last C B a 1 1 (4+exitCarry A 1)
      (4+exitCarry A.reverse 1) 10
      (by simpa only [sixZeroPhase46Inner,hAshape] using h46)
  have hrows := ffba_six_zero_upstream_scalar52 p (exitCarry H 0) a
    (exitCarry C 1) (exitCarry A 1) hp hc ha he hsource rfl hf hterminal
  exact ⟨H,C,p,a,hPshape,hAshape,rfl,hrows⟩

/-- The same phase46 source has last5 or14. Its preceding output is
at most15; singleton A is evaluated separately, without an extra guard. -/
private theorem phase46_before_ten_upper
    (P A B : List Nat) (k : Nat) (hA : bounded A)
    (htrail : Phase52TrailingSources P A)
    (h46 : sixZeroPhase46Inner A=B++[k,10]) : k≤15 := by
  obtain ⟨H,C,p,a,hPshape,hAshape,hCword,hrows⟩ := htrail
  have ha : a=5 ∨ a=14 := by
    rcases hrows with ⟨hp,hc,ha,hf⟩ | ⟨hp,hc,ha,hf⟩
    · exact Or.inl ha
    · exact Or.inr ha
  by_cases hnil : C=[]
  · have hk10 : k=10 := by
      have hh := congrArg (fun W : List Nat => W.reverse.tail.headD 0) h46.symm
      rcases ha with ha5 | ha14
      · simpa only [hAshape,hnil,ha5,sixZeroPhase46Inner,digits,exitCarry,
          List.reverse_append,List.reverse_cons,List.reverse_nil,
          List.nil_append,List.cons_append,List.zipWith_cons_cons,
          List.zipWith_nil_left,List.tail_cons,List.headD_cons,
          Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hh
      · simpa only [hAshape,hnil,ha14,sixZeroPhase46Inner,digits,exitCarry,
          List.reverse_append,List.reverse_cons,List.reverse_nil,
          List.nil_append,List.cons_append,List.zipWith_cons_cons,
          List.zipWith_nil_left,List.tail_cons,List.headD_cons,
          Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hh
    omega
  · obtain ⟨E,d,hCshape⟩ := ffba_three_trailing_pairs_snoc C hnil
    have hC : bounded C := by
      intro n hn
      apply hA n
      rw [hAshape]
      exact List.mem_append_left _ hn
    have he : exitCarry C 1≤1 := exit_bound C 1 (by decide) hC
    have hcell : (a+exitCarry C 1)%10+(d+(a+1)/10)%10=k := by
      have hh := ffba_six_zero_terminal_penultimate E B d a 1 1
        (4+exitCarry A 1) (4+exitCarry A.reverse 1) k 10
        (by simpa only [sixZeroPhase46Inner,hAshape,hCshape,
          List.append_assoc,List.cons_append,List.nil_append] using h46)
      simpa only [hCshape] using hh
    have hsmall : (a+exitCarry C 1)%10≤6 := by
      clear hcell h46 hCword hPshape hAshape hCshape
      rcases ha with rfl | rfl <;> omega
    have hm : (d+(a+1)/10)%10<10 := Nat.mod_lt _ (by decide)
    omega

/-- The actual earlier map fixes K.last10 and D.last2. The same final
source row is then classified by the accepted611 scalar a second time,
now using its genuine forward inlet1 and the actual R last coefficient. -/
theorem six_zero_complete_upstream_trailing
    (P A K D R F : List Nat) (p d : Nat)
    (hP : bounded P) (hA : bounded A) (hK : bounded K) (hD : bounded D)
    (hPne : P≠[]) (hKne : K≠[])
    (hPf : exitCarry P 0=1) (hKf : exitCarry K 1=1)
    (hAword : A=aligned P 0 1) (hDword : D=aligned K 1 1)
    (h46 : sixZeroPhase46Inner A=K)
    (h48 : List.zipWith (·+·) (digits D 1++[2+exitCarry D 1])
      (0::(digits D.reverse 0).reverse)=R++[4])
    (hRshape : R=F++[p,d]) (hd : d=4 ∨ d=8) :
    Phase52TrailingSources P A ∧
      ∃ (H C : List Nat) (k v : Nat),
        K=H++[k,10] ∧ D=C++[v,2] ∧ C=aligned H 1 ((k+1)/10) ∧
        H.length=F.length ∧ C.length=H.length ∧
        exitCarry (H++[k]) 1=1 ∧ exitCarry D 1=0 ∧
        PhaseFiftyFourTrailingRaw.FiftyFourTrailingRows k
          (exitCarry H 1) v (exitCarry (C++[v]) 1) d := by
  obtain ⟨B,D0,hK10,hD2,hD0word,hBf,hDf⟩ :=
    phase48_last_ten A K D R hA hK hD hKne hKf hDword h46 h48
  have htrail := phase46_terminal_ten_sources P A B hP hA hPne hPf
    hAword (h46.trans hK10)
  have hDK : D.length=K.length := by
    simp only [hDword,N152CarrySeparation.NeutralRunInverse.aligned,
      List.length_zipWith,List.length_reverse,digits_length,Nat.min_self]
  have hDR : D.length=R.length := by
    have hh : D.length+1=R.length+1 := by
      simpa only [List.length_zipWith,List.length_append,List.length_cons,
        List.length_nil,digits_length,List.length_reverse,Nat.min_self,
        Nat.reduceAdd] using congrArg List.length h48
    exact Nat.add_right_cancel hh
  have hKtwo : 2≤K.length := by
    rw [← hDK,hDR,hRshape]
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.reduceAdd]
    omega
  have hBne : B≠[] := by
    intro hnil
    simp only [hK10,hnil,List.nil_append,List.length_cons,
      List.length_nil,Nat.reduceAdd] at hKtwo
    omega
  obtain ⟨H,k,hBshape⟩ := ffba_three_trailing_pairs_snoc B hBne
  have hKtwoShape : K=H++[k,10] := by
    simpa only [hBshape,List.append_assoc,List.cons_append,List.nil_append]
      using hK10
  have hk : k≤15 := phase46_before_ten_upper P A H k hA htrail
    (h46.trans hKtwoShape)
  let C := aligned H 1 ((k+1)/10)
  let v := (k+exitCarry H 1)%10+(k+1)%10
  have hD0shape : D0=C++[v] := by
    have hh := hD0word
    rw [hBshape] at hh
    exact hh.trans (by simpa only [C,v] using
      (ffba_three_trailing_pairs_aligned_snoc H k 1 1))
  have hDtwoShape : D=C++[v,2] := by
    simpa only [hD0shape,List.append_assoc,List.cons_append,List.nil_append]
      using hD2
  have hH : bounded H := by
    intro n hn
    apply hK n
    rw [hKtwoShape]
    exact List.mem_append_left _ hn
  have hC : bounded C := by
    intro n hn
    apply hD n
    rw [hDtwoShape]
    exact List.mem_append_left _ hn
  have hD0 : bounded D0 := by
    intro n hn
    apply hD n
    rw [hD2]
    exact List.mem_append_left _ hn
  have hv : v≤18 := by
    apply hD v
    rw [hDtwoShape]
    exact List.mem_append_right C List.mem_cons_self
  have hc : exitCarry H 1≤1 := exit_bound H 1 (by decide) hH
  have he : exitCarry C 1≤1 := exit_bound C 1 (by decide) hC
  have hfbit : exitCarry D0 1≤1 := exit_bound D0 1 (by decide) hD0
  have hsource : (k+exitCarry H 1)/10=1 := by
    simpa only [hBshape,exit_append,exitCarry] using hBf
  have hf : exitCarry D0 1=(v+exitCarry C 1)/10 := by
    simp only [hD0shape,exit_append,exitCarry]
  have hcell : (2+exitCarry D0 1)%10+v%10=d := by
    have hh := ffba_six_zero_terminal_penultimate C (F++[p]) v 2 1 0
      (2+exitCarry D 1) 0 d 4
      (by simpa only [hDtwoShape,hRshape,List.append_assoc,
        List.cons_append,List.nil_append] using h48)
    simpa only [hD0shape,Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] using hh
  have hm : (2+exitCarry D0 1)%10=2+exitCarry D0 1 :=
    Nat.mod_eq_of_lt (by omega)
  have hb : d=2+exitCarry D0 1+v%10 := by
    simpa only [hm] using hcell.symm
  have hrows := ffba_six_zero_upstream_scalar54 k (exitCarry H 1) v
    (exitCarry C 1) (exitCarry D0 1) d hk hc hv he hsource rfl hf hb hd
  have hHF : H.length=F.length := by
    have hh : H.length+2=F.length+2 := by
      simpa only [hKtwoShape,hRshape,List.length_append,List.length_cons,
        List.length_nil,Nat.reduceAdd] using hDK.symm.trans hDR
    exact Nat.add_right_cancel hh
  have hCH : C.length=H.length := by
    simp only [C,N152CarrySeparation.NeutralRunInverse.aligned,
      List.length_zipWith,List.length_reverse,digits_length,Nat.min_self]
  have hHkf : exitCarry (H++[k]) 1=1 := by
    simpa only [hBshape] using hBf
  exact ⟨htrail,H,C,k,v,hKtwoShape,hDtwoShape,rfl,hHF,hCH,hHkf,hDf,
    by simpa only [hD0shape] using hrows⟩

private theorem trailing_last_four_or_eight
    (d p c a x j : Nat) (h : TrailingPairRows d p c a x j) : d=4 ∨ d=8 := by
  rcases h with h | h | h | h | h | h | h | h
  all_goals omega

/-- The source and all output suffixes are the literal physical words.
The two earlier terminal alternatives12/16 remain in the reused record.
The d8/Jlast16 arm is still conditional and now has a correlated K/D end. -/
abbrev SevenSixZeroUpstreamTrailingTrace (Q : Nat → List Nat) : Prop :=
  ∃ (P A K D R J F G H C : List Nat) (p d j k v : Nat),
    Q 45=8::9::7::P ∧ Q 46=(18::14::A)++[14] ∧
    Q 47=16::14::K ∧ Q 48=14::10::D ∧ Q 49=7::6::R ∧ Q 51=7::J ∧
    R=F++[p,d] ∧ J=G++[j] ∧ Phase52TrailingSources P A ∧
    K=H++[k,10] ∧ D=C++[v,2] ∧ C=aligned H 1 ((k+1)/10) ∧
    H.length=F.length ∧ C.length=H.length ∧
    exitCarry (H++[k]) 1=1 ∧ exitCarry D 1=0 ∧
    PhaseFiftyFourTrailingRaw.FiftyFourTrailingRows k
      (exitCarry H 1) v (exitCarry (C++[v]) 1) d ∧
    (d=8 → k=12 ∧ exitCarry H 1=1 ∧ v=6) ∧
    (d=8 → j=16 → p=14 ∧ exitCarry F 0=0 ∧ F≠[] ∧ H≠[] ∧ C≠[])

theorem seven_six_zero_actual_upstream_trailing
    (Q : Nat → List Nat) (hZero : SevenSixZeroFollowingTrace Q)
    (hLeading : SevenSixZeroLeadingTrace Q)
    (hJoin : SevenSixZeroTrailingJoinTrace Q) :
    SevenSixZeroFollowingTrace Q ∧ SevenSixZeroLeadingTrace Q ∧
      SevenSixZeroTrailingJoinTrace Q ∧ SevenSixZeroUpstreamTrailingTrace Q := by
  have hZeroKeep := hZero
  have hLeadingKeep := hLeading
  have hJoinKeep := hJoin
  obtain ⟨w,q,n,r,y,e,h,P0,A0,K0,D0,R0,h45z,h46z,h47z,h48z,h49z,
    hP0,hA0,hK0,hD0,hR0,hPne0,hAne0,hKne0,hDne0,hRne0,
    hqdef,hrdef,hedef,hqb,hrb,heb,hPf0,hKf0,hRf0,hEvenRest⟩ := hZero.1.1.2.2
  obtain ⟨L,M,P,A,K,D,R,E,U,V,T,h43,h44,h45,h46,h47,h48,h49,
    h50,h51,h52,h53,hMdef,hAdef,hDdef,hEdef,hVdef,hE,hU,hV,hT,
    hEne,hUne,hVne,hTne,hDr,hUr,hVr,hTr,hmap44,hmap46,hmap48,
    hmap50,hmap52,hcut46,hcut48,hcut50,hcut52,hLeadingRows,
    hPrecedingRows,hLset,hVhead,hThead,hTlo,hThi⟩ := hLeading
  obtain ⟨D1,R1,X,J,Y,S,h48j,h49j,h50j,h51j,h52j,h53j,
    hfull50,hfull52,hJoined⟩ := hJoin
  obtain ⟨hD1,hR1,hX,hJ,hY,hRhead,hRf,hJf,hXword,hYword,h48map,
    h50map,h52map,hTrail50,hTrail52,hPairs,
    F,B,G,p,d,a,x,j,hRshape,hXshape,hJshape,hBword,
    hRows,hGrows,hNo,hConditional⟩ := hJoined
  have hPsame : P0=P :=
    (List.cons.inj (List.cons.inj (List.cons.inj (h45z.symm.trans h45)).2).2).2
  have hKsame : K0=K :=
    (List.cons.inj (List.cons.inj (h47z.symm.trans h47)).2).2
  have hDsame : D0=D :=
    (List.cons.inj (List.cons.inj (h48z.symm.trans h48)).2).2
  have hRsame : R1=R :=
    (List.cons.inj (List.cons.inj (h49j.symm.trans h49)).2).2
  have hP : bounded P := by simpa only [hPsame] using hP0
  have hK : bounded K := by simpa only [hKsame] using hK0
  have hD : bounded D := by simpa only [hDsame] using hD0
  have hPne : P≠[] := by simpa only [hPsame] using hPne0
  have hKne : K≠[] := by simpa only [hKsame] using hKne0
  have hPf : exitCarry P 0=1 := by simpa only [hPsame] using hPf0
  have hKf : exitCarry K 1=1 := by simpa only [hKsame] using hKf0
  have hAsame : A0=A := by
    have hword : A0=aligned P0 0 1 := hEvenRest.1
    simpa only [hPsame,hAdef] using hword
  have hA : bounded A := by simpa only [hAsame] using hA0
  have hRactual : R=F++[p,d] := by simpa only [hRsame] using hRshape
  have hd := trailing_last_four_or_eight d p (exitCarry F 0) a x j hRows
  obtain ⟨hTrailPA,H,C,k,v,hKend,hDend,hCword,hHF,hCH,hHkf,hDf,hEndRows⟩ :=
    six_zero_complete_upstream_trailing P A K D R F p d
      hP hA hK hD hPne hKne hPf hKf hAdef hDdef hcut46 hcut48
      hRactual hd
  have hEight : d=8 → k=12 ∧ exitCarry H 1=1 ∧ v=6 := by
    intro hd8
    have hh : PhaseFiftyFourTrailingRaw.FiftyFourTrailingRows k
        (exitCarry H 1) v (exitCarry (C++[v]) 1) 8 := by
      simpa only [hd8] using hEndRows
    rcases hh with ⟨hk,hc,hv,hf,hb⟩ |
      ⟨hk,hc,hv,hf,hb⟩ | ⟨hk,hc,hv,hf,hb⟩
    · omega
    · exact ⟨hk,hc,hv⟩
    · omega
  have hEightSixteen : d=8 → j=16 →
      p=14 ∧ exitCarry F 0=0 ∧ F≠[] ∧ H≠[] ∧ C≠[] := by
    intro hd8 hj16
    have hh := hConditional hd8 hj16
    have hFne : F≠[] := hh.2.2.2.2
    have hHne : H≠[] := by
      intro hnil
      apply hFne
      apply List.length_eq_zero.mp
      simpa only [hnil,List.length_nil] using hHF.symm
    have hCne : C≠[] := by
      intro hnil
      apply hHne
      apply List.length_eq_zero.mp
      simpa only [hnil,List.length_nil] using hCH.symm
    exact ⟨hh.1,hh.2.1,hFne,hHne,hCne⟩
  exact ⟨hZeroKeep,hLeadingKeep,hJoinKeep,
    P,A,K,D,R,J,F,G,H,C,p,d,j,k,v,h45,h46,h47,h48,h49,h51j,
    hRactual,hJshape,hTrailPA,hKend,hDend,hCword,hHF,hCH,
    hHkf,hDf,hEndRows,hEight,hEightSixteen⟩
theorem returning_phase43_seven_six_zero_upstream_trailing
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h6 : (Q 49).tail.headD 0=6) :
    ((((((((((SevenContinuationTrace Q ∧ SevenPhase42LowerTrace Q ∧
      (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧ SevenSixZeroFollowingTrace Q) ∧
      SevenSixZeroLeadingTrace Q) ∧
      SevenSixZeroTerminalTrace Q) ∧ SevenSixZeroTrailingJoinTrace Q) ∧ SevenSixZeroUpstreamTrailingTrace Q := by
  have hkeep := returning_phase43_seven_six_zero_trailing_join Q h hsix hp hk7 h6
  have hnew := seven_six_zero_actual_upstream_trailing Q
    hkeep.1.1.1.2 hkeep.1.1.2 hkeep.2
  exact ⟨hkeep,hnew.2.2.2⟩

theorem returning_phase12_two_second9_seven_six_zero_upstream_trailing
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h6 : (Q 49).tail.headD 0=6) :
    ((((((((((SecondNineContinuationTrace Q ∧ SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧
      (Q 49).headD 0=7) ∧ SevenSevenEarlierTrace Q) ∧
      SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧ SevenSixZeroFollowingTrace Q) ∧
      SevenSixZeroLeadingTrace Q) ∧
      SevenSixZeroTerminalTrace Q) ∧ SevenSixZeroTrailingJoinTrace Q) ∧ SevenSixZeroUpstreamTrailingTrace Q := by
  have hkeep := returning_phase12_two_second9_seven_six_zero_trailing_join Q h P hrow12 h9 hk7 h6
  have hnew := seven_six_zero_actual_upstream_trailing Q
    hkeep.1.1.1.2 hkeep.1.1.2 hkeep.2
  exact ⟨hkeep,hnew.2.2.2⟩

#print axioms six_zero_complete_upstream_trailing
#print axioms seven_six_zero_actual_upstream_trailing
#print axioms returning_phase43_seven_six_zero_upstream_trailing
#print axioms returning_phase12_two_second9_seven_six_zero_upstream_trailing

end PhaseFortyThreeSevenSixZeroUpstreamTrailing
end UniformCapLeftTailDynamics
