import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtyTwoSevenSecondRightPeelNonempty
import Lean.PrivateName

/-! Finite boundary parameters for all five same-word cuts.
The initial physical parent and its full first right-peel state are kept.
A transition retains every cut and every actual terminal variable. This
transport statement does not assert that every reachable residual is
nonempty, and it does not give a shorter word a physical parent.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting PhaseThirtyThreeTwelvePreimage PhaseTwentyEightPrefix
open PhaseThirtyFourThirtySixCommonSources
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseThirtyThirtyTwoSevenSecondTailSources
open PhaseThirtyThirtyTwoSevenSecondRightPeel
open PhaseThirtyThirtyTwoSevenSecondRightPeelNonempty
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "c7_boundary_bounded_left" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtyTwoSevenSecondRightPeel
    `UniformCapLeftTailDynamics.PhaseThirtyThirtyTwoSevenSecondRightPeel.bounded_left))
macro "c7_boundary_bounded_last" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtyTwoSevenSecondRightPeel
    `UniformCapLeftTailDynamics.PhaseThirtyThirtyTwoSevenSecondRightPeel.bounded_last))

namespace PhaseThirtyThirtyTwoSevenSecondBoundaryTransport

structure C7CoupledBoundaryState
    (R H A P1 S L K P V B : List Nat)
    (r jR jK jL jP jV jB fR fP fB qK qL qV s b : Nat) : Prop where
  bounds : bounded R ∧ bounded H ∧ bounded A ∧ bounded P1 ∧
    bounded S ∧ bounded L ∧ bounded K ∧ bounded P ∧ bounded V ∧ bounded B
  bits : r≤1 ∧ jR≤1 ∧ jK≤1 ∧ jL≤1 ∧ jP≤1 ∧ jV≤1 ∧ jB≤1 ∧
    fR≤1 ∧ fP≤1 ∧ fB≤1
  boundary_digits : qK≤9 ∧ qL≤9 ∧ qV≤9
  target_terminals : s≤18 ∧ b≤18
  prefixes : S=3::10::R ∧ L=8::r::H ∧ K=13::A ∧ P=(8+r)::P1
  aligned_words :
    H=N152CarrySeparation.NeutralRunInverse.aligned R 1 jR ∧
    L=N152CarrySeparation.NeutralRunInverse.aligned S 1 jR ∧
    V=N152CarrySeparation.NeutralRunInverse.aligned P 1 jP
  ports : r=exitCarry R.reverse jR ∧ exitCarry R 1=fR ∧
    exitCarry S.reverse jR=0 ∧ exitCarry K.reverse jK=1 ∧
    exitCarry P.reverse jP=0 ∧ exitCarry V.reverse jV=1 ∧
    exitCarry B.reverse jB=0 ∧ exitCarry P 1=fP ∧ exitCarry B 1=fB
  r_one_reverse : r=1 → exitCarry P1.reverse jP=0
  phase34_whole : boundaryScan K 0 jK 0 qK=S++[s]
  phase34_residual : boundaryScan A 1 jK (3+exitCarry A.reverse jK) qK=(10::R)++[s]
  phase36_whole : boundaryScan L 0 jL (6+exitCarry L.reverse jL) qL=14::P
  phase36_residual : boundaryScan H 0 jL (r+exitCarry H.reverse jL) qL=P1
  phase32_whole : boundaryScan V 0 jV 0 qV=B++[b]

theorem boundary_scan_length (G : List Nat) (i j p q : Nat) :
    (boundaryScan G i j p q).length=G.length+1 := by
  simp only [boundaryScan,List.length_zipWith,List.length_append,
    List.length_cons,List.length_nil,List.length_reverse,digits_length,
    Nat.reduceAdd,Nat.min_self]

theorem boundary_scan_right_cut (G E : List Nat) (a i j p q e : Nat)
    (hCut : boundaryScan (G++[a]) i j p q=E++[e]) :
    boundaryScan G i ((a+j)/10) p ((a+exitCarry G i)%10)=E ∧
      q+(a+j)%10=e := by
  have hParts := List.append_inj'
    ((boundary_scan_append G a i j p q).symm.trans hCut)
    (show ([q+(a+j)%10] : List Nat).length=[e].length from rfl)
  exact ⟨hParts.1,List.singleton_inj.mp hParts.2⟩

private theorem low_prefix_exit (H : List Nat) (r : Nat) (hr : r≤1) :
    exitCarry (8::r::H) 0=exitCarry H 0 := by
  have hr10 : r/10=0 :=
    Nat.div_eq_of_lt (Nat.lt_of_le_of_lt hr (by decide : (1:Nat)<10))
  simp only [exitCarry,Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero,hr10]

private theorem singleton_quotient_bit (a j : Nat) (ha : a≤18) (hj : j≤1) :
    (a+j)/10≤1 := by
  have hA : bounded [a] := by
    intro x hx
    have hxa : x=a := List.mem_singleton.mp hx
    simpa only [hxa] using ha
  simpa only [exitCarry] using exit_bound [a] j hj hA

theorem first_right_peel_boundary_state
    (S L K P V B R H A P1 : List Nat) (r : Nat)
    (R0 H0 A0 P10 S0 L0 K0 P0 V0 C : List Nat)
    (k s l p v b : Nat) (hr : r≤1)
    (hState : C7RightPeelState S L K P V B R H A P1 r
      R0 H0 A0 P10 S0 L0 K0 P0 V0 C k s l p v b) :
    C7CoupledBoundaryState R0 H0 A0 P10 S0 L0 K0 P0 V0 C
      r 1 ((k+1)/10) (l/10) 0 (v/10) 1
      (exitCarry R0 1) (exitCarry P0 1) (exitCarry C 1)
      ((k+exitCarry K0 0)%10) ((l+exitCarry H0 0)%10)
      ((v+exitCarry V0 0)%10) s b := by
  obtain ⟨hR0,hH0,hA0,hP10,hS0,hL0,hK0,hP0,hV0,hC⟩ := hState.bounds
  obtain ⟨hrDef,hRf,hSr,hKr,hPr,hVr,hCne,hCr,hCf⟩ := hState.ports
  obtain ⟨hjK,hjL,hjV,hqK,hqL,hqV⟩ := hState.finite_boundaries
  obtain ⟨hk,hsLow,hs,hl,hRows,hb⟩ := hState.terminal_choices
  have hKf : exitCarry K0 0=exitCarry A0 1 := by
    rw [hState.prefixes.2.2.1]
    rfl
  have hLf : exitCarry L0 0=exitCarry H0 0 := by
    rw [hState.prefixes.2.1]
    exact low_prefix_exit H0 r hr
  have hbBound : b≤18 := by
    rcases hb with h12 | h16
    · simpa only [h12] using (by decide : (12:Nat)≤18)
    · simpa only [h16] using (by decide : (16:Nat)≤18)
  exact {
    bounds := hState.bounds
    bits := ⟨hr,by decide,hjK,hjL,by decide,hjV,by decide,hRf,
      exit_bound P0 1 (by decide) hP0,exit_bound C 1 (by decide) hC⟩
    boundary_digits := ⟨hqK,by simpa only [hLf] using hqL,hqV⟩
    target_terminals := ⟨hs,hbBound⟩
    prefixes := hState.prefixes
    aligned_words := hState.aligned_words
    ports := ⟨hrDef,rfl,hSr,hKr,hPr,hVr,hCr,rfl,rfl⟩
    r_one_reverse := hState.r_one_reverse
    phase34_whole := hState.phase34_whole
    phase34_residual := by simpa only [hKf] using hState.phase34_residual
    phase36_whole := by simpa only [hLf] using hState.phase36_whole
    phase36_residual := hState.phase36_residual
    phase32_whole := hState.phase32_whole }

/-- Every cut is transported on the same four supplied last-cell splits. -/
theorem coupled_boundary_right_step
    (R H A P1 S L K P V B : List Nat)
    (r jR jK jL jP jV jB fR fP fB qK qL qV s b : Nat)
    (hState : C7CoupledBoundaryState R H A P1 S L K P V B
      r jR jK jL jP jV jB fR fP fB qK qL qV s b)
    (R1 A1 P11 B1 : List Nat) (s1 k1 p1 b1 : Nat)
    (hRsplit : R=R1++[s1]) (hAsplit : A=A1++[k1])
    (hP1split : P1=P11++[p1]) (hBsplit : B=B1++[b1]) :
    ∃ H1 S1 L1 K1 P01 V1 l1 v1,
      H=H1++[l1] ∧ S=S1++[s1] ∧ L=L1++[l1] ∧
      K=K1++[k1] ∧ P=P01++[p1] ∧ V=V1++[v1] ∧
      l1=(s1+exitCarry R1 1)%10+(s1+jR)%10 ∧
      v1=(p1+exitCarry P01 1)%10+(p1+jP)%10 ∧
      qK+(k1+jK)%10=s ∧ qL+(l1+jL)%10=p1 ∧ qV+(v1+jV)%10=b ∧
      fR=(s1+exitCarry R1 1)/10 ∧
      fP=(p1+exitCarry P01 1)/10 ∧ fB=(b1+exitCarry B1 1)/10 ∧
      C7CoupledBoundaryState R1 H1 A1 P11 S1 L1 K1 P01 V1 B1
        r ((s1+jR)/10) ((k1+jK)/10) ((l1+jL)/10)
        ((p1+jP)/10) ((v1+jV)/10) ((b1+jB)/10)
        (exitCarry R1 1) (exitCarry P01 1) (exitCarry B1 1)
        ((k1+exitCarry K1 0)%10) ((l1+exitCarry H1 0)%10)
        ((v1+exitCarry V1 0)%10) s1 b1 ∧
      R1.length<R.length ∧ A1.length<A.length ∧
      P11.length<P1.length ∧ B1.length<B.length := by
  obtain ⟨hR,hH,hA,hP1,hS,hL,hK,hP,hV,hB⟩ := hState.bounds
  obtain ⟨hr,hjR,hjK,hjL,hjP,hjV,hjB,hfR,hfP,hfB⟩ := hState.bits
  obtain ⟨hSshape,hLshape,hKshape,hPshape⟩ := hState.prefixes
  obtain ⟨hHword,hLword,hVword⟩ := hState.aligned_words
  obtain ⟨hrDef,hRf,hSr,hKr,hPr,hVr,hBr,hPf,hBf⟩ := hState.ports
  let H1 := N152CarrySeparation.NeutralRunInverse.aligned R1 1 ((s1+jR)/10)
  let l1 := (s1+exitCarry R1 1)%10+(s1+jR)%10
  have hHsplit : H=H1++[l1] := by
    rw [hHword,hRsplit,aligned_append]
    simp only [List.reverse_cons,List.reverse_nil,List.nil_append,exitCarry,
      N152CarrySeparation.NeutralRunInverse.aligned,digits,
      List.zipWith_cons_cons,List.zipWith_nil_left,H1,l1]
  let S1 := 3::10::R1
  let L1 := 8::r::H1
  let K1 := 13::A1
  let P01 := (8+r)::P11
  have hSsplit : S=S1++[s1] := by rw [hSshape,hRsplit]; rfl
  have hLsplit : L=L1++[l1] := by rw [hLshape,hHsplit]; rfl
  have hKsplit : K=K1++[k1] := by rw [hKshape,hAsplit]; rfl
  have hPsplit : P=P01++[p1] := by rw [hPshape,hP1split]; rfl
  have hS1f : exitCarry S1 1=exitCarry R1 1 := rfl
  have hK1f : exitCarry K1 0=exitCarry A1 1 := rfl
  have hL1f : exitCarry L1 0=exitCarry H1 0 := low_prefix_exit H1 r hr
  have hLsplitAligned :
      L=N152CarrySeparation.NeutralRunInverse.aligned S1 1 ((s1+jR)/10)++[l1] := by
    rw [hLword,hSsplit,aligned_append]
    simp only [List.reverse_cons,List.reverse_nil,List.nil_append,exitCarry,
      N152CarrySeparation.NeutralRunInverse.aligned,digits,
      List.zipWith_cons_cons,List.zipWith_nil_left,hS1f,l1]
  have hL1word :
      L1=N152CarrySeparation.NeutralRunInverse.aligned S1 1 ((s1+jR)/10) :=
    (List.append_left_inj [l1]).mp (hLsplit.symm.trans hLsplitAligned)
  let V1 := N152CarrySeparation.NeutralRunInverse.aligned P01 1 ((p1+jP)/10)
  let v1 := (p1+exitCarry P01 1)%10+(p1+jP)%10
  have hVsplit : V=V1++[v1] := by
    rw [hVword,hPsplit,aligned_append]
    simp only [List.reverse_cons,List.reverse_nil,List.nil_append,exitCarry,
      N152CarrySeparation.NeutralRunInverse.aligned,digits,
      List.zipWith_cons_cons,List.zipWith_nil_left,V1,v1]
  have hR1 : bounded R1 := c7_boundary_bounded_left R R1 s1 hR hRsplit
  have hA1 : bounded A1 := c7_boundary_bounded_left A A1 k1 hA hAsplit
  have hP11 : bounded P11 := c7_boundary_bounded_left P1 P11 p1 hP1 hP1split
  have hB1 : bounded B1 := c7_boundary_bounded_left B B1 b1 hB hBsplit
  have hH1 : bounded H1 := c7_boundary_bounded_left H H1 l1 hH hHsplit
  have hS1 : bounded S1 := c7_boundary_bounded_left S S1 s1 hS hSsplit
  have hL1 : bounded L1 := c7_boundary_bounded_left L L1 l1 hL hLsplit
  have hK1 : bounded K1 := c7_boundary_bounded_left K K1 k1 hK hKsplit
  have hP01 : bounded P01 := c7_boundary_bounded_left P P01 p1 hP hPsplit
  have hV1 : bounded V1 := c7_boundary_bounded_left V V1 v1 hV hVsplit
  have hs1 : s1≤18 := c7_boundary_bounded_last R R1 s1 hR hRsplit
  have hk1 : k1≤18 := c7_boundary_bounded_last A A1 k1 hA hAsplit
  have hp1 : p1≤18 := c7_boundary_bounded_last P1 P11 p1 hP1 hP1split
  have hb1 : b1≤18 := c7_boundary_bounded_last B B1 b1 hB hBsplit
  have hl1 : l1≤18 := c7_boundary_bounded_last H H1 l1 hH hHsplit
  have hv1 : v1≤18 := c7_boundary_bounded_last V V1 v1 hV hVsplit
  have hKmap : boundaryScan (K1++[k1]) 0 jK 0 qK=(S1++[s1])++[s] := by
    simpa only [hKsplit,hSsplit] using hState.phase34_whole
  have hKpeel := boundary_scan_right_cut K1 (S1++[s1]) k1 0 jK 0 qK s hKmap
  have hAmap : boundaryScan (A1++[k1]) 1 jK (3+exitCarry A.reverse jK) qK=
      ((10::R1)++[s1])++[s] := by
    simpa only [hAsplit,hRsplit,List.cons_append] using hState.phase34_residual
  have hApeel := boundary_scan_right_cut A1 ((10::R1)++[s1]) k1 1 jK
    (3+exitCarry A.reverse jK) qK s hAmap
  have hLmap : boundaryScan (L1++[l1]) 0 jL (6+exitCarry L.reverse jL) qL=
      (14::P01)++[p1] := by
    simpa only [hLsplit,hPsplit,List.cons_append] using hState.phase36_whole
  have hLpeel := boundary_scan_right_cut L1 (14::P01) l1 0 jL
    (6+exitCarry L.reverse jL) qL p1 hLmap
  have hHmap : boundaryScan (H1++[l1]) 0 jL (r+exitCarry H.reverse jL) qL=
      P11++[p1] := by
    simpa only [hHsplit,hP1split] using hState.phase36_residual
  have hHpeel := boundary_scan_right_cut H1 P11 l1 0 jL
    (r+exitCarry H.reverse jL) qL p1 hHmap
  have hVmap : boundaryScan (V1++[v1]) 0 jV 0 qV=(B1++[b1])++[b] := by
    simpa only [hVsplit,hBsplit] using hState.phase32_whole
  have hVpeel := boundary_scan_right_cut V1 (B1++[b1]) v1 0 jV 0 qV b hVmap
  have hrNew : r=exitCarry R1.reverse ((s1+jR)/10) := by
    simpa only [hRsplit,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,exitCarry] using hrDef
  have hSrNew : exitCarry S1.reverse ((s1+jR)/10)=0 := by
    simpa only [hSsplit,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,exitCarry] using hSr
  have hKrNew : exitCarry K1.reverse ((k1+jK)/10)=1 := by
    simpa only [hKsplit,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,exitCarry] using hKr
  have hPrNew : exitCarry P01.reverse ((p1+jP)/10)=0 := by
    simpa only [hPsplit,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,exitCarry] using hPr
  have hVrNew : exitCarry V1.reverse ((v1+jV)/10)=1 := by
    simpa only [hVsplit,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,exitCarry] using hVr
  have hBrNew : exitCarry B1.reverse ((b1+jB)/10)=0 := by
    simpa only [hBsplit,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,exitCarry] using hBr
  have hP1rNew : r=1 → exitCarry P11.reverse ((p1+jP)/10)=0 := by
    intro hOne
    simpa only [hP1split,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,exitCarry] using hState.r_one_reverse hOne
  have hRfStep : fR=(s1+exitCarry R1 1)/10 := by
    simpa only [hRsplit,exit_append,exitCarry] using hRf.symm
  have hPfStep : fP=(p1+exitCarry P01 1)/10 := by
    simpa only [hPsplit,exit_append,exitCarry] using hPf.symm
  have hBfStep : fB=(b1+exitCarry B1 1)/10 := by
    simpa only [hBsplit,exit_append,exitCarry] using hBf.symm
  have hAcutNew : boundaryScan A1 1 ((k1+jK)/10)
      (3+exitCarry A1.reverse ((k1+jK)/10))
      ((k1+exitCarry K1 0)%10)=(10::R1)++[s1] := by
    simpa only [hAsplit,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,exitCarry,hK1f] using hApeel.1
  have hLcutNew : boundaryScan L1 0 ((l1+jL)/10)
      (6+exitCarry L1.reverse ((l1+jL)/10))
      ((l1+exitCarry H1 0)%10)=14::P01 := by
    simpa only [hLsplit,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,exitCarry,hL1f] using hLpeel.1
  have hHcutNew : boundaryScan H1 0 ((l1+jL)/10)
      (r+exitCarry H1.reverse ((l1+jL)/10))
      ((l1+exitCarry H1 0)%10)=P11 := by
    simpa only [hHsplit,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,exitCarry] using hHpeel.1
  have hNew : C7CoupledBoundaryState R1 H1 A1 P11 S1 L1 K1 P01 V1 B1
      r ((s1+jR)/10) ((k1+jK)/10) ((l1+jL)/10)
      ((p1+jP)/10) ((v1+jV)/10) ((b1+jB)/10)
      (exitCarry R1 1) (exitCarry P01 1) (exitCarry B1 1)
      ((k1+exitCarry K1 0)%10) ((l1+exitCarry H1 0)%10)
      ((v1+exitCarry V1 0)%10) s1 b1 := {
    bounds := ⟨hR1,hH1,hA1,hP11,hS1,hL1,hK1,hP01,hV1,hB1⟩
    bits := ⟨hr,singleton_quotient_bit s1 jR hs1 hjR,
      singleton_quotient_bit k1 jK hk1 hjK,singleton_quotient_bit l1 jL hl1 hjL,
      singleton_quotient_bit p1 jP hp1 hjP,singleton_quotient_bit v1 jV hv1 hjV,
      singleton_quotient_bit b1 jB hb1 hjB,exit_bound R1 1 (by decide) hR1,
      exit_bound P01 1 (by decide) hP01,exit_bound B1 1 (by decide) hB1⟩
    boundary_digits := ⟨Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : (0:Nat)<10)),
      Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : (0:Nat)<10)),
      Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : (0:Nat)<10))⟩
    target_terminals := ⟨hs1,hb1⟩
    prefixes := ⟨rfl,rfl,rfl,rfl⟩
    aligned_words := ⟨rfl,hL1word,rfl⟩
    ports := ⟨hrNew,rfl,hSrNew,hKrNew,hPrNew,hVrNew,hBrNew,rfl,rfl⟩
    r_one_reverse := hP1rNew
    phase34_whole := hKpeel.1
    phase34_residual := hAcutNew
    phase36_whole := hLcutNew
    phase36_residual := hHcutNew
    phase32_whole := hVpeel.1 }
  have hProper : R1.length<R.length ∧ A1.length<A.length ∧
      P11.length<P1.length ∧ B1.length<B.length := by
    simpa only [hRsplit,hAsplit,hP1split,hBsplit,List.length_append,
      List.length_cons,List.length_nil] using
      (show R1.length<R1.length+1 ∧ A1.length<A1.length+1 ∧
        P11.length<P11.length+1 ∧ B1.length<B1.length+1 from
        ⟨Nat.lt_add_one _,Nat.lt_add_one _,Nat.lt_add_one _,Nat.lt_add_one _⟩)
  exact ⟨H1,S1,L1,K1,P01,V1,l1,v1,hHsplit,hSsplit,hLsplit,hKsplit,hPsplit,hVsplit,
    rfl,rfl,hKpeel.2,hHpeel.2,hVpeel.2,hRfStep,hPfStep,hBfStep,hNew,hProper⟩

abbrev C7CoupledBoundarySuccessor
    (R H A P1 S L K P V B : List Nat)
    (r jR jK jL jP jV jB fR fP fB qK qL qV s b : Nat) : Prop :=
  ∃ R1 A1 P11 B1 s1 k1 p1 b1,
    R=R1++[s1] ∧ A=A1++[k1] ∧ P1=P11++[p1] ∧ B=B1++[b1] ∧
    ∃ H1 S1 L1 K1 P01 V1 l1 v1,
      H=H1++[l1] ∧ S=S1++[s1] ∧ L=L1++[l1] ∧
      K=K1++[k1] ∧ P=P01++[p1] ∧ V=V1++[v1] ∧
      l1=(s1+exitCarry R1 1)%10+(s1+jR)%10 ∧
      v1=(p1+exitCarry P01 1)%10+(p1+jP)%10 ∧
      qK+(k1+jK)%10=s ∧ qL+(l1+jL)%10=p1 ∧ qV+(v1+jV)%10=b ∧
      fR=(s1+exitCarry R1 1)/10 ∧
      fP=(p1+exitCarry P01 1)/10 ∧ fB=(b1+exitCarry B1 1)/10 ∧
      C7CoupledBoundaryState R1 H1 A1 P11 S1 L1 K1 P01 V1 B1
        r ((s1+jR)/10) ((k1+jK)/10) ((l1+jL)/10)
        ((p1+jP)/10) ((v1+jV)/10) ((b1+jB)/10)
        (exitCarry R1 1) (exitCarry P01 1) (exitCarry B1 1)
        ((k1+exitCarry K1 0)%10) ((l1+exitCarry H1 0)%10)
        ((v1+exitCarry V1 0)%10) s1 b1 ∧
      R1.length<R.length ∧ A1.length<A.length ∧
      P11.length<P1.length ∧ B1.length<B.length

theorem coupled_boundary_has_successor
    (R H A P1 S L K P V B : List Nat)
    (r jR jK jL jP jV jB fR fP fB qK qL qV s b : Nat)
    (hState : C7CoupledBoundaryState R H A P1 S L K P V B
      r jR jK jL jP jV jB fR fP fB qK qL qV s b)
    (hRne : R≠[]) :
    C7CoupledBoundarySuccessor R H A P1 S L K P V B
      r jR jK jL jP jV jB fR fP fB qK qL qV s b := by
  have hKS : K.length=S.length := by
    have hLen := congrArg List.length hState.phase34_whole
    exact Nat.add_right_cancel
      (by simpa only [boundary_scan_length,List.length_append,
        List.length_cons,List.length_nil] using hLen)
  have hAne : A≠[] := by
    intro hNil
    simp only [hState.prefixes.2.2.1,hNil,hState.prefixes.1,
      List.length_cons,List.length_nil] at hKS
    have hBad : (0:Nat)=R.length+1 := Nat.succ.inj hKS
    exact Nat.noConfusion hBad
  have hP1ne : P1≠[] := by
    intro hNil
    have hLen := congrArg List.length hState.phase36_residual
    simp only [hNil,List.length_nil,boundary_scan_length] at hLen
    exact Nat.noConfusion hLen
  have hVB : V.length=B.length := by
    have hLen := congrArg List.length hState.phase32_whole
    exact Nat.add_right_cancel
      (by simpa only [boundary_scan_length,List.length_append,
        List.length_cons,List.length_nil] using hLen)
  have hVP : V.length=P.length := by
    rw [hState.aligned_words.2.2,aligned_length]
  have hBne : B≠[] := by
    intro hNil
    have hPzero : P.length=0 := by
      simpa only [hNil,List.length_nil] using hVP.symm.trans hVB
    simp only [hState.prefixes.2.2.2,List.length_cons] at hPzero
    exact Nat.noConfusion hPzero
  obtain ⟨R1,s1,hRsplit⟩ := c7_next34_split_last R hRne
  obtain ⟨A1,k1,hAsplit⟩ := c7_next34_split_last A hAne
  obtain ⟨P11,p1,hP1split⟩ := c7_next34_split_last P1 hP1ne
  obtain ⟨B1,b1,hBsplit⟩ := c7_next34_split_last B hBne
  exact ⟨R1,A1,P11,B1,s1,k1,p1,b1,hRsplit,hAsplit,hP1split,hBsplit,
    coupled_boundary_right_step R H A P1 S L K P V B
      r jR jK jL jP jV jB fR fP fB qK qL qV s b hState
      R1 A1 P11 B1 s1 k1 p1 b1 hRsplit hAsplit hP1split hBsplit⟩

/-- The broad transported family has a nil border.
This is not an actual physical trace or a reachability claim. -/
theorem coupled_boundary_nil_border :
    C7CoupledBoundaryState [] [] [6] [6] [3,10] [8,1]
      [13,6] [9,6] [9,13] [9,3]
      1 1 0 1 0 0 1 1 0 0 3 4 9 9 12 := by
  exact {
    bounds := by simp [bounded]
    bits := by decide
    boundary_digits := by decide
    target_terminals := by decide
    prefixes := ⟨rfl,rfl,rfl,rfl⟩
    aligned_words := ⟨rfl,rfl,rfl⟩
    ports := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    r_one_reverse := by intro _; rfl
    phase34_whole := rfl
    phase34_residual := rfl
    phase36_whole := rfl
    phase36_residual := rfl
    phase32_whole := rfl }

theorem not_all_coupled_states_nonempty :
    ¬(∀ (R H A P1 S L K P V B : List Nat)
      (r jR jK jL jP jV jB fR fP fB qK qL qV s b : Nat),
      C7CoupledBoundaryState R H A P1 S L K P V B
        r jR jK jL jP jV jB fR fP fB qK qL qV s b → R≠[]) := by
  intro hAll
  exact (hAll [] [] [6] [6] [3,10] [8,1] [13,6] [9,6] [9,13] [9,3]
    1 1 0 1 0 0 1 1 0 0 3 4 9 9 12 coupled_boundary_nil_border) rfl

abbrev C7FiniteBoundaryInitialData (S L K P V B : List Nat) : Prop :=
  ∃ R H A r P1,
    bounded R ∧ bounded H ∧ bounded A ∧ bounded P1 ∧
    S=3::10::R ∧ L=8::r::H ∧ K=13::A ∧
    r=exitCarry R.reverse 1 ∧ r≤1 ∧ H=N152CarrySeparation.NeutralRunInverse.aligned R 1 1 ∧
    exitCarry R 1=1 ∧
    phase34Scan A 1 (3+exitCarry A.reverse 1)=(10::R)++[10] ∧
    P=(8+r)::P1 ∧ P1=phase36Scan H 0 (r+exitCarry H.reverse 0) ∧
    exitCarry P1 r=0 ∧ (r=1 → exitCarry P1.reverse 0=0) ∧
    ∃ R0 H0 A0 P10 S0 L0 K0 P0 V0 C k s l p v b,
      C7RightPeelState S L K P V B R H A P1 r
        R0 H0 A0 P10 S0 L0 K0 P0 V0 C k s l p v b ∧ R0≠[] ∧
      C7CoupledBoundaryState R0 H0 A0 P10 S0 L0 K0 P0 V0 C
      r 1 ((k+1)/10) (l/10) 0 (v/10) 1
      (exitCarry R0 1) (exitCarry P0 1) (exitCarry C 1)
      ((k+exitCarry K0 0)%10) ((l+exitCarry H0 0)%10)
      ((v+exitCarry V0 0)%10) s b ∧
      C7CoupledBoundarySuccessor R0 H0 A0 P10 S0 L0 K0 P0 V0 C
      r 1 ((k+1)/10) (l/10) 0 (v/10) 1
      (exitCarry R0 1) (exitCarry P0 1) (exitCarry C 1)
      ((k+exitCarry K0 0)%10) ((l+exitCarry H0 0)%10)
      ((v+exitCarry V0 0)%10) s b

theorem c7_finite_boundary_initial_data (S L K P V B : List Nat)
    (hData : C7RightPeelNonemptyData S L K P V B) :
    C7FiniteBoundaryInitialData S L K P V B := by
  obtain ⟨R,H,A,r,P1,hR,hH,hA,hP1,hSshape,hLshape,hKshape,
    hrDef,hr,hHword,hRf,hAcut,hPshape,hHcut,hP1f,hP1r,
    R0,H0,A0,P10,S0,L0,K0,P0,V0,C,k,s,l,p,v,b,hState,hRne⟩ := hData
  have hFinite : C7CoupledBoundaryState R0 H0 A0 P10 S0 L0 K0 P0 V0 C
      r 1 ((k+1)/10) (l/10) 0 (v/10) 1
      (exitCarry R0 1) (exitCarry P0 1) (exitCarry C 1)
      ((k+exitCarry K0 0)%10) ((l+exitCarry H0 0)%10)
      ((v+exitCarry V0 0)%10) s b :=
    first_right_peel_boundary_state S L K P V B R H A P1 r
      R0 H0 A0 P10 S0 L0 K0 P0 V0 C k s l p v b hr hState
  have hNext : C7CoupledBoundarySuccessor R0 H0 A0 P10 S0 L0 K0 P0 V0 C
      r 1 ((k+1)/10) (l/10) 0 (v/10) 1
      (exitCarry R0 1) (exitCarry P0 1) (exitCarry C 1)
      ((k+exitCarry K0 0)%10) ((l+exitCarry H0 0)%10)
      ((v+exitCarry V0 0)%10) s b :=
    coupled_boundary_has_successor R0 H0 A0 P10 S0 L0 K0 P0 V0 C
      r 1 ((k+1)/10) (l/10) 0 (v/10) 1
      (exitCarry R0 1) (exitCarry P0 1) (exitCarry C 1)
      ((k+exitCarry K0 0)%10) ((l+exitCarry H0 0)%10)
      ((v+exitCarry V0 0)%10) s b hFinite hRne
  exact ⟨R,H,A,r,P1,hR,hH,hA,hP1,hSshape,hLshape,hKshape,
    hrDef,hr,hHword,hRf,hAcut,hPshape,hHcut,hP1f,hP1r,
    R0,H0,A0,P10,S0,L0,K0,P0,V0,C,k,s,l,p,v,b,hState,hRne,hFinite,hNext⟩

abbrev C7SecondFiniteBoundaryInitialTrace (Q : Nat → List Nat) (B : List Nat) : Prop :=
  C7SecondRightPeelNonemptyTrace Q B ∧
  ∃ P V T U S L K,
    bounded P ∧ bounded V ∧ bounded T ∧ bounded U ∧
    bounded S ∧ bounded L ∧ bounded K ∧ bounded (Q 28) ∧
    P≠[] ∧ S≠[] ∧ L≠[] ∧
    Q 31=4::5::9::9::4::7::10::14::P ∧
    Q 32=8::10::18::18::8::15::1::9::V ∧
    Q 29=10::6::5::T ∧ Q 30=0::13::10::U ∧
    exitCarry P.reverse 0=0 ∧ exitCarry P 1=0 ∧
    V=N152CarrySeparation.NeutralRunInverse.aligned P 1 0 ∧ exitCarry V.reverse 0=1 ∧
    phase32AfterSecond V 9 0=B++[16] ∧
    exitCarry T 0=1 ∧ exitCarry T.reverse 1=0 ∧ U=N152CarrySeparation.NeutralRunInverse.aligned T 0 1 ∧
    phase28Prefix (Q 28)=(10::6::5::T)++[10] ∧
    phase36Scan U 1 (exitCarry U.reverse 0)=9::9::4::7::10::14::P ∧
    T=4::5::6::6::13::S ∧ U=8::10::12::13::6::L ∧
    exitCarry S 1=1 ∧ exitCarry S.reverse 1=0 ∧ L=N152CarrySeparation.NeutralRunInverse.aligned S 1 1 ∧
    phase36Scan L 0 (6+exitCarry L.reverse 0)=14::P ∧
    exitCarry K.reverse 1=1 ∧ phase34Scan K 0 0=S++[10]
      ∧ C7SecondTerminalShape S L K P ∧ C7FiniteBoundaryInitialData S L K P V B

theorem returning_phase31_c7_finite_boundary_initial
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (B : List Nat)
    (h33 : Q 33=12::9::10::18::17::14::7::11::B) :
    C7SecondFiniteBoundaryInitialTrace Q B := by
  have hKeep : C7SecondRightPeelNonemptyTrace Q B :=
    returning_phase31_c7_right_peel_nonempty Q h B h33
  have hParts : C7SecondRightPeelNonemptyTrace Q B := hKeep
  obtain ⟨hOld,P,V,T,U,S,L,K,hP,hV,hT,hU,hS,hL,hK,hD,hPne,hSne,hLne,
    h31,h32,h29,h30,hPr,hPf,hVword,hVr,hVcut,hTf,hTr,hUword,h28,hScan,
    hTshape,hUshape,hSf,hSr,hLword,hSmallScan,hKr,hKcut,hShape,hData⟩ := hParts
  exact ⟨hKeep,P,V,T,U,S,L,K,hP,hV,hT,hU,hS,hL,hK,hD,hPne,hSne,hLne,
    h31,h32,h29,h30,hPr,hPf,hVword,hVr,hVcut,hTf,hTr,hUword,h28,hScan,
    hTshape,hUshape,hSf,hSr,hLword,hSmallScan,hKr,hKcut,hShape,
    c7_finite_boundary_initial_data S L K P V B hData⟩

#print axioms boundary_scan_length
#print axioms boundary_scan_right_cut
#print axioms first_right_peel_boundary_state
#print axioms coupled_boundary_right_step
#print axioms coupled_boundary_has_successor
#print axioms coupled_boundary_nil_border
#print axioms not_all_coupled_states_nonempty
#print axioms c7_finite_boundary_initial_data
#print axioms returning_phase31_c7_finite_boundary_initial
end PhaseThirtyThirtyTwoSevenSecondBoundaryTransport
end UniformCapLeftTailDynamics
