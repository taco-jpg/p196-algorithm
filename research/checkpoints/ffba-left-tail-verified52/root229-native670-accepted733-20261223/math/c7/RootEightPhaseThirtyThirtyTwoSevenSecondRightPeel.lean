import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtyTwoSevenSecondTerminalPair
import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenThirtySmallOnePrefixInverse
import Lean.PrivateName

/-! Complete right-peel equations for the same actual c7 residuals.
All three full scan cuts and the K/A and L/H routes are transported.
The physical parent is retained literally; no shorter word is asserted
to inherit ReturningLeftCap, and no closed descent is claimed.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting PhaseThirtyThreeTwelvePreimage PhaseTwentyEightPrefix
open PhaseThirtyFourThirtySixCommonSources
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseThirtyThirtyTwoSevenSecondTailSources
open PhaseThirtyThirtyTwoSevenSecondNextTerminal
open PhaseThirtyThirtyTwoSevenSecondLastPorts
open PhaseThirtyThirtyTwoSevenSecondReversePort
open PhaseThirtyThirtyTwoSevenSecondTerminalPair
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "c7_peel_terminal_ten" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTwelveTerminalSources
    `UniformCapLeftTailDynamics.PhaseThirtyThreeTwelveTerminalSources.terminal10_scalar))

namespace PhaseThirtyThirtyTwoSevenSecondRightPeel

def boundaryScan (G : List Nat) (i j p q : Nat) : List Nat :=
  List.zipWith (·+·) (digits G i++[q])
    (p::(digits G.reverse j).reverse)

theorem boundary_scan_append (G : List Nat) (a i j p q : Nat) :
    boundaryScan (G++[a]) i j p q =
      boundaryScan G i ((a+j)/10) p ((a+exitCarry G i)%10) ++
        [q+(a+j)%10] := by
  let H := (digits G.reverse ((a+j)/10)).reverse
  have hr : (digits (G++[a]).reverse j).reverse=H++[(a+j)%10] := by
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,digits,H]
  have hd : digits (G++[a]) i=digits G i++[(a+exitCarry G i)%10] := by
    simp only [digits_append,digits]
  have hlen : (digits G i++[(a+exitCarry G i)%10]).length=(p::H).length := by
    simp only [List.length_append,List.length_cons,List.length_nil,
      List.length_reverse,digits_length,H,Nat.add_zero]
  unfold boundaryScan
  rw [hr,hd]
  change List.zipWith (·+·)
      ((digits G i++[(a+exitCarry G i)%10])++[q])
      ((p::H)++[(a+j)%10]) =
    List.zipWith (·+·) (digits G i++[(a+exitCarry G i)%10]) (p::H) ++
      [q+(a+j)%10]
  rw [List.zipWith_append hlen]
  rfl

theorem padded_scan_right_cut (G E : List Nat) (a i j p t e : Nat)
    (hCut : paddedScan (G++[a]) i j p t=E++[e]) :
    boundaryScan G i ((a+j)/10) p ((a+exitCarry G i)%10)=E ∧
      t+(a+exitCarry G i)/10+(a+j)%10=e := by
  have hWhole :
      paddedScan (G++[a]) i j p t =
        boundaryScan G i ((a+j)/10) p ((a+exitCarry G i)%10) ++
          [t+(a+exitCarry G i)/10+(a+j)%10] := by
    change boundaryScan (G++[a]) i j p (t+exitCarry (G++[a]) i)=_
    rw [boundary_scan_append,exit_append]
    rfl
  have hParts := List.append_inj' (hWhole.symm.trans hCut)
    (show ([t+(a+exitCarry G i)/10+(a+j)%10] : List Nat).length=[e].length from rfl)
  exact ⟨hParts.1,List.singleton_inj.mp hParts.2⟩

private theorem bounded_left (X Y : List Nat) (a : Nat)
    (hX : bounded X) (hWord : X=Y++[a]) : bounded Y := by
  intro x hx
  apply hX x
  rw [hWord]
  exact List.mem_append.mpr (Or.inl hx)

private theorem bounded_last (X Y : List Nat) (a : Nat)
    (hX : bounded X) (hWord : X=Y++[a]) : a≤18 := by
  apply hX a
  rw [hWord]
  exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))

private theorem carry_bit_cases (q : Nat) (hq : q≤1) : q=0 ∨ q=1 := by omega

private theorem last_one_bounds (s q : Nat) (hs : s≤18) (hq : q≤1)
    (hPort : (s+q)/10=1) : 9≤s ∧ (s+1)/10=1 := by omega

private theorem finite_boundary_bounds (k l v x y z : Nat)
    (hk : k≤18) (hl : l≤18) (hv : v≤18) :
    (k+1)/10≤1 ∧ l/10≤1 ∧ v/10≤1 ∧
      (k+x)%10≤9 ∧ (l+y)%10≤9 ∧ (v+z)%10≤9 := by
  have hK := Nat.mod_lt (k+x) (by decide : 0<10)
  have hL := Nat.mod_lt (l+y) (by decide : 0<10)
  have hV := Nat.mod_lt (v+z) (by decide : 0<10)
  omega

/-- Complete transported cuts, without identifying the new state with the old one. -/
structure C7RightPeelState
    (S L K P V B R H A P1 : List Nat) (r : Nat)
    (R0 H0 A0 P10 S0 L0 K0 P0 V0 C : List Nat)
    (k s l p v b : Nat) : Prop where
  bounds : bounded R0 ∧ bounded H0 ∧ bounded A0 ∧ bounded P10 ∧
    bounded S0 ∧ bounded L0 ∧ bounded K0 ∧ bounded P0 ∧ bounded V0 ∧ bounded C
  splits : R=R0++[s] ∧ H=H0++[l] ∧ A=A0++[k] ∧ P1=P10++[p] ∧
    S=S0++[s] ∧ L=L0++[l] ∧ K=K0++[k] ∧ P=P0++[p] ∧ V=V0++[v] ∧ B=C++[b]
  prefixes : S0=3::10::R0 ∧ L0=8::r::H0 ∧ K0=13::A0 ∧ P0=(8+r)::P10
  aligned_words : H0=N152CarrySeparation.NeutralRunInverse.aligned R0 1 1 ∧ L0=N152CarrySeparation.NeutralRunInverse.aligned S0 1 1 ∧ V0=N152CarrySeparation.NeutralRunInverse.aligned P0 1 0
  terminal_choices : (k=5 ∨ k=14) ∧ 9≤s ∧ s≤18 ∧ l≤18 ∧
    ((p=4 ∧ exitCarry P0 1=0 ∧ v=8) ∨ (p=8 ∧ exitCarry P0 1=1 ∧ v=17)) ∧
    (b=12 ∨ b=16)
  ports : r=exitCarry R0.reverse 1 ∧ exitCarry R0 1≤1 ∧
    exitCarry S0.reverse 1=0 ∧ exitCarry K0.reverse ((k+1)/10)=1 ∧
    exitCarry P0.reverse 0=0 ∧ exitCarry V0.reverse (v/10)=1 ∧
    C≠[] ∧ exitCarry C.reverse 1=0 ∧
    ((b=12 ∧ exitCarry C 1=0) ∨ (b=16 ∧ exitCarry C 1=1))
  r_one_reverse : r=1 → exitCarry P10.reverse 0=0
  phase34_whole : boundaryScan K0 0 ((k+1)/10) 0
    ((k+exitCarry K0 0)%10)=S0++[s]
  phase34_residual : boundaryScan A0 1 ((k+1)/10)
    (3+exitCarry A0.reverse ((k+1)/10))
    ((k+exitCarry A0 1)%10)=(10::R0)++[s]
  phase36_whole : boundaryScan L0 0 (l/10)
    (6+exitCarry L0.reverse (l/10))
    ((l+exitCarry L0 0)%10)=14::P0
  phase36_residual : boundaryScan H0 0 (l/10)
    (r+exitCarry H0.reverse (l/10))
    ((l+exitCarry H0 0)%10)=P10
  phase32_whole : boundaryScan V0 0 (v/10) 0
    ((v+exitCarry V0 0)%10)=C++[b]
  terminal_equations :
    4+(k+exitCarry K0 0)/10+(k+1)%10=10 ∧
    2+(l+exitCarry H0 0)/10+l%10=p ∧
    8+(v+exitCarry V0 0)/10+v%10=16
  finite_boundaries :
    (k+1)/10≤1 ∧ l/10≤1 ∧ v/10≤1 ∧
    (k+exitCarry K0 0)%10≤9 ∧
    (l+exitCarry H0 0)%10≤9 ∧
    (v+exitCarry V0 0)%10≤9
  proper_prefixes :
    K0.length<K.length ∧ R0.length<R.length ∧ P0.length<P.length ∧ C.length<B.length

abbrev C7RightPeelData (S L K P V B : List Nat) : Prop :=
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
        R0 H0 A0 P10 S0 L0 K0 P0 V0 C k s l p v b

theorem c7_right_peel_same_words
    (S L K P V B C : List Nat) (b : Nat)
    (hS : bounded S) (hL : bounded L) (hK : bounded K)
    (hP : bounded P) (hV : bounded V) (hC : bounded C)
    (hSr : exitCarry S.reverse 1=0) (hLword : L=N152CarrySeparation.NeutralRunInverse.aligned S 1 1)
    (hKr : exitCarry K.reverse 1=1)
    (hKcut : phase34Scan K 0 0=S++[10])
    (hLcut : phase36Scan L 0 (6+exitCarry L.reverse 0)=14::P)
    (hPr : exitCarry P.reverse 0=0)
    (hVword : V=N152CarrySeparation.NeutralRunInverse.aligned P 1 0) (hVr : exitCarry V.reverse 0=1)
    (hVcut : phase32AfterSecond V 9 0=B++[16])
    (hShape : C7SecondTerminalShape S L K P)
    (hRows : C7SamePTerminalRows P V)
    (hB : B=C++[b]) (hCne : C≠[]) (hCr : exitCarry C.reverse 1=0)
    (hCf : (b=12 ∧ exitCarry C 1=0) ∨ (b=16 ∧ exitCarry C 1=1)) :
    C7RightPeelData S L K P V B := by
  obtain ⟨R,H,A,r,P1,hR,hH,hA,hP1,hSshape,hLshape,hKshape,
    hrDef,hr,hHword,hRf,hAcut,hPshape,hHcut,hP1f,hP1r⟩ := hShape
  have hPlast : P.getLastD 0=4 ∨ P.getLastD 0=8 := by
    rcases hRows with ⟨X,hX,hPX,hXf,hVX,hVf⟩ | ⟨X,hX,hPX,hXf,hVX,hVf⟩
    · exact Or.inl (by rw [hPX,List.getLastD_concat])
    · exact Or.inr (by rw [hPX,List.getLastD_concat])
  have hRne : R≠[] := by
    intro hNil
    have hHnil : H=[] := by
      simpa only [hNil,N152CarrySeparation.NeutralRunInverse.aligned,digits,List.reverse_nil,List.zipWith_nil_left] using hHword
    have hr1 : r=1 := by simpa only [hNil,List.reverse_nil,exitCarry] using hrDef
    have hP1three : P1=[3] := by
      simpa only [hHnil,hr1,phase36Scan,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,Nat.reduceAdd] using hHcut
    have hPthree : P=[9,3] := by
      simpa only [hr1,hP1three,Nat.reduceAdd] using hPshape
    have hbad : (3:Nat)=4 ∨ (3:Nat)=8 := by
      simpa only [hPthree] using hPlast
    rcases hbad with h4 | h8
    · exact (by decide : (3:Nat)≠4) h4
    · exact (by decide : (3:Nat)≠8) h8
  obtain ⟨R0,s,hRsplit⟩ := c7_next34_split_last R hRne
  have hR0 : bounded R0 := bounded_left R R0 s hR hRsplit
  have hs : s≤18 := bounded_last R R0 s hR hRsplit
  have hR0f : exitCarry R0 1≤1 := exit_bound R0 1 (by decide) hR0
  have hsPort : (s+exitCarry R0 1)/10=1 := by
    simpa only [hRsplit,exit_append,exitCarry] using hRf
  have hsBounds := last_one_bounds s (exitCarry R0 1) hs hR0f hsPort
  have hsLower : 9≤s := hsBounds.1
  have hsQuot : (s+1)/10=1 := hsBounds.2
  let H0 := N152CarrySeparation.NeutralRunInverse.aligned R0 1 1
  let l := (s+exitCarry R0 1)%10+(s+1)%10
  have hHsplit : H=H0++[l] := by
    rw [hHword,hRsplit,aligned_append]
    simpa only [List.reverse_cons,List.reverse_nil,List.nil_append,exitCarry,
      hsQuot,N152CarrySeparation.NeutralRunInverse.aligned,digits,List.zipWith_cons_cons,List.zipWith_nil_left,H0,l]
  let S0 := 3::10::R0
  let L0 := 8::r::H0
  have hSsplit : S=S0++[s] := by rw [hSshape,hRsplit]; rfl
  have hLsplit : L=L0++[l] := by rw [hLshape,hHsplit]; rfl
  have hS0 : bounded S0 := bounded_left S S0 s hS hSsplit
  have hL0 : bounded L0 := bounded_left L L0 l hL hLsplit
  have hH0 : bounded H0 := bounded_left H H0 l hH hHsplit
  have hl : l≤18 := bounded_last H H0 l hH hHsplit
  have hS0f : exitCarry S0 1=exitCarry R0 1 := rfl
  have hLsplitAligned : L=N152CarrySeparation.NeutralRunInverse.aligned S0 1 1++[l] := by
    rw [hLword,hSsplit,aligned_append]
    simpa only [List.reverse_cons,List.reverse_nil,List.nil_append,exitCarry,
      hsQuot,N152CarrySeparation.NeutralRunInverse.aligned,digits,List.zipWith_cons_cons,List.zipWith_nil_left,hS0f,l]
  have hL0word : L0=N152CarrySeparation.NeutralRunInverse.aligned S0 1 1 :=
    (List.append_left_inj [l]).mp (hLsplit.symm.trans hLsplitAligned)
  have hKlen : K.length=S.length := by
    have hh := congrArg List.length hKcut
    change (paddedScan K 0 1 0 4).length=(S++[10]).length at hh
    have hhOne : K.length+1=S.length+1 := by
      simpa only [padded_scan_length,List.length_append,List.length_cons,List.length_nil] using hh
    exact Nat.add_right_cancel hhOne
  have hAne : A≠[] := by
    intro hNil
    simp only [hKshape,hNil,hSshape,List.length_cons,List.length_nil] at hKlen
    have hBad : (0:Nat)=R.length+1 := Nat.succ.inj hKlen
    exact Nat.noConfusion hBad
  obtain ⟨A0,k,hAsplit⟩ := c7_next34_split_last A hAne
  let K0 := 13::A0
  have hKsplit : K=K0++[k] := by rw [hKshape,hAsplit]; rfl
  have hA0 : bounded A0 := bounded_left A A0 k hA hAsplit
  have hK0 : bounded K0 := bounded_left K K0 k hK hKsplit
  have hk : k≤18 := bounded_last K K0 k hK hKsplit
  have hP1ne : P1≠[] := by
    intro hNil
    have hh := congrArg List.length hHcut
    change P1.length=(paddedScan H 0 0 (r+exitCarry H.reverse 0) 2).length at hh
    simp only [hNil,List.length_nil,padded_scan_length] at hh
    exact Nat.noConfusion hh
  obtain ⟨P10,p,hP1split⟩ := c7_next34_split_last P1 hP1ne
  let P0 := (8+r)::P10
  have hPsplit : P=P0++[p] := by rw [hPshape,hP1split]; rfl
  have hP10 : bounded P10 := bounded_left P1 P10 p hP1 hP1split
  have hP0 : bounded P0 := bounded_left P P0 p hP hPsplit
  have hpRows : (p=4 ∧ exitCarry P0 1=0) ∨ (p=8 ∧ exitCarry P0 1=1) := by
    rcases hRows with ⟨X,hX,hPX,hXf,hVX,hVf⟩ | ⟨X,hX,hPX,hXf,hVX,hVf⟩
    · have hh := List.append_inj' (hPsplit.symm.trans hPX)
        (show ([p] : List Nat).length=[4].length from rfl)
      exact Or.inl ⟨List.singleton_inj.mp hh.2,by simpa only [hh.1] using hXf⟩
    · have hh := List.append_inj' (hPsplit.symm.trans hPX)
        (show ([p] : List Nat).length=[8].length from rfl)
      exact Or.inr ⟨List.singleton_inj.mp hh.2,by simpa only [hh.1] using hXf⟩
  have hpQuot : p/10=0 := by
    rcases hpRows with ⟨h4,_⟩ | ⟨h8,_⟩
    · simp only [h4,Nat.reduceDiv]
    · simp only [h8,Nat.reduceDiv]
  let V0 := N152CarrySeparation.NeutralRunInverse.aligned P0 1 0
  let v := (p+exitCarry P0 1)%10+p%10
  have hVsplit : V=V0++[v] := by
    rw [hVword,hPsplit,aligned_append]
    simpa only [List.reverse_cons,List.reverse_nil,List.nil_append,exitCarry,
      Nat.add_zero,hpQuot,N152CarrySeparation.NeutralRunInverse.aligned,digits,List.zipWith_cons_cons,List.zipWith_nil_left,V0,v]
  have hV0 : bounded V0 := bounded_left V V0 v hV hVsplit
  have hv : v≤18 := bounded_last V V0 v hV hVsplit
  have hpvRows :
      (p=4 ∧ exitCarry P0 1=0 ∧ v=8) ∨
      (p=8 ∧ exitCarry P0 1=1 ∧ v=17) := by
    rcases hpRows with ⟨h4,h0⟩ | ⟨h8,h1⟩
    · exact Or.inl ⟨h4,h0,by simp only [v,h4,h0,Nat.reduceAdd,Nat.reduceMod]⟩
    · exact Or.inr ⟨h8,h1,by simp only [v,h8,h1,Nat.reduceAdd,Nat.reduceMod]⟩
  have hKmap : paddedScan (K0++[k]) 0 1 0 4=(S0++[s])++[10] := by
    simpa only [hKsplit,hSsplit] using hKcut
  have hKpeel := padded_scan_right_cut K0 (S0++[s]) k 0 1 0 4 10 hKmap
  have hAmap : paddedScan (A0++[k]) 1 1 (3+exitCarry A.reverse 1) 4=
      ((10::R0)++[s])++[10] := by
    simpa only [hAsplit,hRsplit,List.cons_append] using hAcut
  have hApeel := padded_scan_right_cut A0 ((10::R0)++[s]) k 1 1
    (3+exitCarry A.reverse 1) 4 10 hAmap
  have hLmap : paddedScan (L0++[l]) 0 0 (6+exitCarry L.reverse 0) 2=
      (14::P0)++[p] := by
    simpa only [hLsplit,hPsplit,List.cons_append] using hLcut
  have hLpeel := padded_scan_right_cut L0 (14::P0) l 0 0
    (6+exitCarry L.reverse 0) 2 p hLmap
  have hHmap : paddedScan (H0++[l]) 0 0 (r+exitCarry H.reverse 0) 2=P10++[p] := by
    simpa only [hHsplit,hP1split] using hHcut.symm
  have hHpeel := padded_scan_right_cut H0 P10 l 0 0
    (r+exitCarry H.reverse 0) 2 p hHmap
  have hVmap : paddedScan (V0++[v]) 0 0 0 8=(C++[b])++[16] := by
    simpa only [phase32AfterSecond,hVr,Nat.reduceAdd,Nat.reduceMod,
      hVsplit,hB,paddedScan] using hVcut
  have hVpeel := padded_scan_right_cut V0 (C++[b]) v 0 0 0 8 16 hVmap
  have hK0f : exitCarry K0 0≤1 := exit_bound K0 0 (by decide) hK0
  have hkRows : k=5 ∨ k=14 :=
    c7_peel_terminal_ten k (exitCarry K0 0) hk hK0f hKpeel.2
  have hrPeel : r=exitCarry R0.reverse 1 := by
    simpa only [hRsplit,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,exitCarry,hsQuot] using hrDef
  have hSrPeel : exitCarry S0.reverse 1=0 := by
    simpa only [hSsplit,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,exitCarry,hsQuot] using hSr
  have hKrPeel : exitCarry K0.reverse ((k+1)/10)=1 := by
    simpa only [hKsplit,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,exitCarry] using hKr
  have hPrPeel : exitCarry P0.reverse 0=0 := by
    simpa only [hPsplit,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,exitCarry,Nat.add_zero,hpQuot] using hPr
  have hVrPeel : exitCarry V0.reverse (v/10)=1 := by
    simpa only [hVsplit,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,exitCarry,Nat.add_zero] using hVr
  have hP1rPeel : r=1 → exitCarry P10.reverse 0=0 := by
    intro hOne
    simpa only [hP1split,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,exitCarry,Nat.add_zero,hpQuot] using hP1r hOne
  have hAcutPeel : boundaryScan A0 1 ((k+1)/10)
      (3+exitCarry A0.reverse ((k+1)/10))
      ((k+exitCarry A0 1)%10)=(10::R0)++[s] := by
    simpa only [hAsplit,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,exitCarry] using hApeel.1
  have hLcutPeel : boundaryScan L0 0 (l/10)
      (6+exitCarry L0.reverse (l/10))
      ((l+exitCarry L0 0)%10)=14::P0 := by
    simpa only [hLsplit,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,exitCarry,Nat.add_zero] using hLpeel.1
  have hHcutPeel : boundaryScan H0 0 (l/10)
      (r+exitCarry H0.reverse (l/10))
      ((l+exitCarry H0 0)%10)=P10 := by
    simpa only [hHsplit,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,exitCarry,Nat.add_zero] using hHpeel.1
  have hVcutPeel : boundaryScan V0 0 (v/10) 0
      ((v+exitCarry V0 0)%10)=C++[b] := by
    simpa only [Nat.add_zero] using hVpeel.1
  have hFinite :
      (k+1)/10≤1 ∧ l/10≤1 ∧ v/10≤1 ∧
      (k+exitCarry K0 0)%10≤9 ∧
      (l+exitCarry H0 0)%10≤9 ∧
      (v+exitCarry V0 0)%10≤9 := by
    exact finite_boundary_bounds k l v (exitCarry K0 0) (exitCarry H0 0)
      (exitCarry V0 0) hk hl hv
  have hProper :
      K0.length<K.length ∧ R0.length<R.length ∧ P0.length<P.length ∧ C.length<B.length := by
    simpa only [hKsplit,hRsplit,hPsplit,hB,List.length_append,
      List.length_cons,List.length_nil] using
      (show K0.length<K0.length+1 ∧ R0.length<R0.length+1 ∧
        P0.length<P0.length+1 ∧ C.length<C.length+1 from
        ⟨Nat.lt_add_one _,Nat.lt_add_one _,Nat.lt_add_one _,Nat.lt_add_one _⟩)
  refine ⟨R,H,A,r,P1,hR,hH,hA,hP1,hSshape,hLshape,hKshape,
    hrDef,hr,hHword,hRf,hAcut,hPshape,hHcut,hP1f,hP1r,
    R0,H0,A0,P10,S0,L0,K0,P0,V0,C,k,s,l,p,v,b,?_⟩
  exact {
    bounds := ⟨hR0,hH0,hA0,hP10,hS0,hL0,hK0,hP0,hV0,hC⟩
    splits := ⟨hRsplit,hHsplit,hAsplit,hP1split,hSsplit,hLsplit,hKsplit,hPsplit,hVsplit,hB⟩
    prefixes := ⟨rfl,rfl,rfl,rfl⟩
    aligned_words := ⟨rfl,hL0word,rfl⟩
    terminal_choices := ⟨hkRows,hsLower,hs,hl,hpvRows,
      by rcases hCf with ⟨h12,_⟩ | ⟨h16,_⟩
         · exact Or.inl h12
         · exact Or.inr h16⟩
    ports := ⟨hrPeel,hR0f,hSrPeel,hKrPeel,hPrPeel,hVrPeel,hCne,hCr,hCf⟩
    r_one_reverse := hP1rPeel
    phase34_whole := hKpeel.1
    phase34_residual := hAcutPeel
    phase36_whole := hLcutPeel
    phase36_residual := hHcutPeel
    phase32_whole := hVcutPeel
    terminal_equations := ⟨hKpeel.2,by simpa only [Nat.add_zero] using hHpeel.2,
      by simpa only [Nat.add_zero] using hVpeel.2⟩
    finite_boundaries := hFinite
    proper_prefixes := hProper }

abbrev C7SecondRightPeelTrace (Q : Nat → List Nat) (B : List Nat) : Prop :=
  C7SecondTerminalPairTrace Q B ∧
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
      ∧ C7SecondTerminalShape S L K P ∧ C7RightPeelData S L K P V B

theorem returning_phase31_c7_right_peel
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (B : List Nat)
    (h33 : Q 33=12::9::10::18::17::14::7::11::B) :
    C7SecondRightPeelTrace Q B := by
  have hKeep : C7SecondTerminalPairTrace Q B :=
    returning_phase31_c7_same_C_two_ports Q h B h33
  have hTerminal : C7SecondTerminalTrace Q B := hKeep.1.1.1.1
  obtain ⟨hOld,P,V,T,U,S,L,K,hP,hV,hT,hU,hS,hL,hK,hD,hPne,hSne,hLne,
    h31,h32,h29,h30,hPr,hPf,hVword,hVr,hVcut,hTf,hTr,hUword,h28,hScan,
    hTshape,hUshape,hSf,hSr,hLword,hSmallScan,hKr,hKcut,hShape⟩ := hTerminal
  have hRows := (c7_same_P_terminal_sources P V B
    hP hV hPne hPf hVword hVcut).2.2
  have hPeel : C7RightPeelData S L K P V B := by
    rcases hKeep.2 with ⟨C,u,hC,hCne,hB,hCf,hCr,h34,h34f⟩ |
      ⟨C,u,hC,hCne,hB,hCf,hCr,h34,h34f⟩
    · exact c7_right_peel_same_words S L K P V B C 12 hS hL hK hP hV hC
        hSr hLword hKr hKcut hSmallScan hPr hVword hVr hVcut hShape hRows
        hB hCne hCr (Or.inl ⟨rfl,hCf⟩)
    · exact c7_right_peel_same_words S L K P V B C 16 hS hL hK hP hV hC
        hSr hLword hKr hKcut hSmallScan hPr hVword hVr hVcut hShape hRows
        hB hCne hCr (Or.inr ⟨rfl,hCf⟩)
  exact ⟨hKeep,P,V,T,U,S,L,K,hP,hV,hT,hU,hS,hL,hK,hD,hPne,hSne,hLne,
    h31,h32,h29,h30,hPr,hPf,hVword,hVr,hVcut,hTf,hTr,hUword,h28,hScan,
    hTshape,hUshape,hSf,hSr,hLword,hSmallScan,hKr,hKcut,hShape,hPeel⟩

/-- The two actual P terminals require different reflected scan states.
The high row is not silently treated as the original inlet0/pad8 map. -/
theorem c7_right_peel_phase32_states
    (S L K P V B R H A P1 : List Nat) (r : Nat)
    (R0 H0 A0 P10 S0 L0 K0 P0 V0 C : List Nat)
    (k s l p v b : Nat)
    (hState : C7RightPeelState S L K P V B R H A P1 r
      R0 H0 A0 P10 S0 L0 K0 P0 V0 C k s l p v b) :
    (p=4 ∧ v=8 ∧ exitCarry P0 1=0 ∧ exitCarry V0.reverse 0=1 ∧
      paddedScan V0 0 0 0 8=C++[b]) ∨
    (p=8 ∧ v=17 ∧ exitCarry P0 1=1 ∧ exitCarry V0.reverse 1=1 ∧
      paddedScan V0 0 1 0 7=C++[b]) := by
  obtain ⟨hR0,hH0,hA0,hP10,hS0,hL0,hK0,hP0,hV0,hC⟩ := hState.bounds
  have hq := exit_bound V0 0 (by decide) hV0
  have hqCases : exitCarry V0 0=0 ∨ exitCarry V0 0=1 := carry_bit_cases _ hq
  obtain ⟨hk,hs0,hs1,hl,hpv,hb⟩ := hState.terminal_choices
  obtain ⟨hr,hRf,hSr,hKr,hPr,hVr,hCne,hCr,hCf⟩ := hState.ports
  rcases hpv with ⟨hp,hPf,hv⟩ | ⟨hp,hPf,hv⟩
  · have hm : (8+exitCarry V0 0)%10=8+exitCarry V0 0 := by
      rcases hqCases with h0 | h1
      · simp only [h0,Nat.reduceAdd,Nat.reduceMod]
      · simp only [h1,Nat.reduceAdd,Nat.reduceMod]
    refine Or.inl ⟨hp,hv,hPf,?_,?_⟩
    · simpa only [hv,Nat.reduceDiv] using hVr
    · simpa only [hv,Nat.reduceDiv,hm,boundaryScan,paddedScan] using hState.phase32_whole
  · have hm : (17+exitCarry V0 0)%10=7+exitCarry V0 0 := by
      rcases hqCases with h0 | h1
      · simp only [h0,Nat.reduceAdd,Nat.reduceMod]
      · simp only [h1,Nat.reduceAdd,Nat.reduceMod]
    refine Or.inr ⟨hp,hv,hPf,?_,?_⟩
    · simpa only [hv,Nat.reduceDiv] using hVr
    · simpa only [hv,Nat.reduceDiv,hm,boundaryScan,paddedScan] using hState.phase32_whole

#print axioms boundary_scan_append
#print axioms padded_scan_right_cut
#print axioms c7_right_peel_same_words
#print axioms returning_phase31_c7_right_peel
#print axioms c7_right_peel_phase32_states
end PhaseThirtyThirtyTwoSevenSecondRightPeel
end UniformCapLeftTailDynamics
