import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixThirtyEightTenThirteenSevenActual
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourFifthEighteenPreimages
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourEight
import Lean.PrivateName

/-! Necessary same-word restrictions for the actual u1/d3/a0 branch.
The complete phase34 terminal10, phase36 terminal4 and phase38 residual
equations are retained. The suffix after the forced 9,9,14 has reverse
inlet1 carry0; no inference from a whole-word reverse carry to its tail
is used. SOURCE_ONLY: independent review and native compilation pending. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyNinePrefixFilters PhaseThirtyFiveOnePullback
open PhaseThirtyFourThirtySixFourCellSources
open PhaseThirtyFourThirtySixThreeSevenSources
open PhaseThirtySixThirtyEightTenThirteenSevenActual
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourEight
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "seven_one_aligned_zero" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourThree
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourThree.aligned_one_zero_source))
macro "seven_one_first_eleven" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourThirtySixFifthEighteen
    `UniformCapLeftTailDynamics.PhaseThirtyFourThirtySixFifthEighteen.first_eleven_source))
macro "seven_one_high_aligned" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourThirtySixFifthEighteen
    `UniformCapLeftTailDynamics.PhaseThirtyFourThirtySixFifthEighteen.selected_fifth_source))
macro "seven_one_phase34_cons" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourThirtySixFifthEighteen
    `UniformCapLeftTailDynamics.PhaseThirtyFourThirtySixFifthEighteen.phase34_cell_cons))
macro "seven_one_low_eighteen" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourFifthEighteenPreimages
    `UniformCapLeftTailDynamics.PhaseThirtyFourFifthEighteenPreimages.aligned_eighteen_source_zero))

namespace PhaseThirtyFourThirtyEightTenThirteenSevenOneZeroSources

private theorem zero_state_ten_source (g r : Nat)
    (hg : g≤18) (hr : r≤1)
    (hhead : g%10+(g+r)/10=10) : g=9 ∧ r=1 := by
  by_cases hlow : g<10
  · have hmod : g%10=g := Nat.mod_eq_of_lt hlow
    rw [hmod] at hhead
    have hq : (g+r)/10≤1 := by omega
    exact ⟨by omega,by omega⟩
  · have hmod : g%10=g-10 := by omega
    have hq : (g+r)/10=1 := by omega
    rw [hmod,hq] at hhead
    omega

theorem phase38_one_high_reverse_sources
    (D R W : List Nat) (hD : bounded D) (hR : bounded R) (hRne : R≠[])
    (hDr : exitCarry D.reverse 0=1) (hRword : R=aligned D 0 0)
    (hMap : phase38Scan R 0 (1+exitCarry R.reverse 0)=1::W) :
    R=aligned D 0 0 ∧
    phase38Scan R 0 (1+exitCarry R.reverse 0)=1::W ∧
    ∃ D1 V,
      D=10::D1 ∧ R=0::V ∧ bounded D1 ∧ bounded V ∧
      exitCarry D1.reverse 0=0 ∧ V=aligned D1 1 0 ∧
      exitCarry R.reverse 0=0 ∧
      W=phase38Scan V 0 (exitCarry V.reverse 0) := by
  obtain ⟨g,V,hRshape⟩ := List.exists_cons_of_ne_nil hRne
  have hg : g≤18 := hR g (by rw [hRshape]; exact List.mem_cons_self)
  have hV : bounded V := fun x hx =>
    hR x (by rw [hRshape]; exact List.mem_cons_of_mem g hx)
  have hrV : exitCarry V.reverse 0≤1 := exit_bound V.reverse 0 (by decide)
    (fun x hx => hV x (List.mem_reverse.mp hx))
  have hhead : g%10+1+(g+exitCarry V.reverse 0)/10=1 := by
    simpa only [hRshape,phase38_scan_cons,List.headD_cons,Nat.add_zero,
      List.reverse_cons,exit_append,exitCarry,Nat.add_assoc]
      using congrArg (fun L : List Nat => L.headD 0) hMap
  have hq : (g+exitCarry V.reverse 0)/10=0 := by omega
  have hlow : g<10 := by omega
  have hg0 : g=0 := by
    rw [Nat.mod_eq_of_lt hlow] at hhead
    omega
  have hAligned : aligned D 0 0=0::V := by
    simpa only [hg0] using hRword.symm.trans hRshape
  obtain ⟨a,D1,hDshape,ha,hD1,hrD,hquot,hzero,hRest⟩ :=
    aligned_zero_cons_inverse D V 0 1 hD hDr hAligned
  have ha10 : a=10 := by omega
  have hD1r : exitCarry D1.reverse 0=0 := by omega
  have hDfull : D=10::D1 := by simpa only [ha10] using hDshape
  have hRfull : R=0::V := by simpa only [hg0] using hRshape
  have hVword : V=aligned D1 1 0 := by
    simpa only [ha10,Nat.reduceDiv] using hRest.symm
  have hRr : exitCarry R.reverse 0=0 := by
    simpa only [hRshape,List.reverse_cons,exit_append,exitCarry] using hq
  have hCells := List.cons.inj
    ((phase38_scan_cons 0 V 0 (1+exitCarry R.reverse 0)).symm.trans
      (by simpa only [hRfull] using hMap))
  have hrem : (0+exitCarry V.reverse 0)%10=exitCarry V.reverse 0 := by
    simpa only [Nat.zero_add] using
      (Nat.mod_eq_of_lt (by omega : exitCarry V.reverse 0<10))
  have hTail : W=phase38Scan V 0 (exitCarry V.reverse 0) := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv,hrem] using hCells.2.symm
  exact ⟨hRword,hMap,D1,V,hDfull,hRfull,hD1,hV,hD1r,hVword,hRr,hTail⟩

theorem phase36_three_zero_ten_aligned_sources
    (A G D1 : List Nat) (hA : bounded A) (hAne : A≠[])
    (hG : bounded G) (hAf : exitCarry A 1=1)
    (hAr : exitCarry A.reverse 1=1) (hGword : G=aligned A 1 1)
    (hcut : (3::0::10::D1)++[4]=phase36Scan G 0 (3+exitCarry G.reverse 0)) :
    G=aligned A 1 1 ∧
    (3::0::10::D1)++[4]=phase36Scan G 0 (3+exitCarry G.reverse 0) ∧
    ∃ E F,
      A=9::9::14::E ∧ G=0::0::9::F ∧
      bounded E ∧ E≠[] ∧ bounded F ∧ F≠[] ∧
      exitCarry E 1=1 ∧ exitCarry E.reverse 1=0 ∧
      F=aligned E 1 1 ∧ exitCarry F.reverse 0=1 ∧
      D1++[4]=phase36Scan F 0 0 := by
  obtain ⟨a,B,g,H,hAshape,hGshape,hB,hBne,hH,hHne,hHword,hBf,hRows,hcutH⟩ :=
    phase36_aligned_three_seven_sources A G (0::10::D1) 3
      hA hAne hG hAf hAr hGword (Or.inl rfl) hcut
  have hFirst : a=9 ∧ exitCarry B.reverse 1=1 ∧ g=0 := by
    rcases hRows with h3 | h7 | h7
    · exact ⟨h3.2.1,h3.2.2.1,h3.2.2.2⟩
    · exact False.elim ((by decide : ¬(3:Nat)=7) h7.1)
    · exact False.elim ((by decide : ¬(3:Nat)=7) h7.1)
  have hHr : exitCarry H.reverse 0≤1 := exit_bound H.reverse 0 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  have hHcut : (0::10::D1)++[4]=phase36Scan H 0 (exitCarry H.reverse 0) := by
    simpa only [hFirst.2.2,Nat.reduceDiv,Nat.zero_add,
      Nat.mod_eq_of_lt (by omega : exitCarry H.reverse 0<10)] using hcutH
  obtain ⟨b,C,hBshape⟩ := List.exists_cons_of_ne_nil hBne
  have hb : b≤18 := hB b (by rw [hBshape]; exact List.mem_cons_self)
  have hC : bounded C := fun x hx =>
    hB x (by rw [hBshape]; exact List.mem_cons_of_mem b hx)
  have hrC : exitCarry C.reverse 1≤1 := exit_bound C.reverse 1 (by decide)
    (fun x hx => hC x (List.mem_reverse.mp hx))
  let q := (b+1)%10+(b+exitCarry C.reverse 1)%10
  let I := aligned C ((b+1)/10) 1
  have hHshape : H=q::I := by
    simpa only [hBshape,aligned_cons,q,I] using hHword
  have hI : bounded I := fun x hx =>
    hH x (by rw [hHshape]; exact List.mem_cons_of_mem q hx)
  have hrI : exitCarry I.reverse 0≤1 := exit_bound I.reverse 0 (by decide)
    (fun x hx => hI x (List.mem_reverse.mp hx))
  have hzero : q%10+(q+exitCarry I.reverse 0)/10=0 := by
    simpa only [List.cons_append,hHshape,phase36_scan_cons,List.headD_cons,
      Nat.add_zero,List.reverse_cons,exit_append,exitCarry]
      using (congrArg (fun L : List Nat => L.headD 0) hHcut).symm
  have hqdiv : (q+exitCarry I.reverse 0)/10=0 := by omega
  have hqlow : q<10 := by omega
  have hq0 : q=0 := by
    rw [Nat.mod_eq_of_lt hqlow] at hzero
    omega
  have hSecond := seven_one_aligned_zero b (exitCarry C.reverse 1)
    hb hrC (by simpa only [q] using hq0)
  have hIword : I=aligned C 1 1 := by
    simp only [I,hSecond.1,Nat.reduceAdd,Nat.reduceDiv]
  have hCf : exitCarry C 1=1 := by
    simpa only [hBshape,hSecond.1,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hBf
  have hIcut : (10::D1)++[4]=phase36Scan I 0 (exitCarry I.reverse 0) := by
    have hh := congrArg List.tail hHcut
    simpa only [List.cons_append,hHshape,phase36_scan_cons,List.tail_cons,hq0,
      Nat.reduceAdd,Nat.reduceDiv,Nat.zero_add,
      Nat.mod_eq_of_lt (by omega : exitCarry I.reverse 0<10)] using hh
  have hCne : C≠[] := by
    intro hn
    have hInil : I=[] := by
      simp only [hIword,hn,N152CarrySeparation.NeutralRunInverse.aligned,
        digits,List.reverse_nil,List.zipWith_nil_left]
    have hlen : D1.length+2=1 := by
      have hh := congrArg List.length hIcut
      simp only [hInil,phase36Scan,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        List.length_append,List.length_cons,List.length_nil,
        Nat.zero_add,Nat.reduceAdd] at hh
      omega
    omega
  obtain ⟨c,E,hCshape⟩ := List.exists_cons_of_ne_nil hCne
  have hc : c≤18 := hC c (by rw [hCshape]; exact List.mem_cons_self)
  have hE : bounded E := fun x hx =>
    hC x (by rw [hCshape]; exact List.mem_cons_of_mem c hx)
  have hrE : exitCarry E.reverse 1≤1 := exit_bound E.reverse 1 (by decide)
    (fun x hx => hE x (List.mem_reverse.mp hx))
  let v := (c+1)%10+(c+exitCarry E.reverse 1)%10
  let F := aligned E ((c+1)/10) 1
  have hIshape : I=v::F := by
    simpa only [hCshape,aligned_cons,v,F] using hIword
  have hv : v≤18 := hI v (by rw [hIshape]; exact List.mem_cons_self)
  have hF : bounded F := fun x hx =>
    hI x (by rw [hIshape]; exact List.mem_cons_of_mem v hx)
  have hrF : exitCarry F.reverse 0≤1 := exit_bound F.reverse 0 (by decide)
    (fun x hx => hF x (List.mem_reverse.mp hx))
  have hten : v%10+(v+exitCarry F.reverse 0)/10=10 := by
    simpa only [List.cons_append,hIshape,phase36_scan_cons,List.headD_cons,
      Nat.add_zero,List.reverse_cons,exit_append,exitCarry]
      using (congrArg (fun L : List Nat => L.headD 0) hIcut).symm
  have hThird := zero_state_ten_source v (exitCarry F.reverse 0) hv hrF hten
  have hPortC : (c+exitCarry E.reverse 1)/10=1 := by
    simpa only [hCshape,List.reverse_cons,exit_append,exitCarry] using hSecond.2
  have hSelected := seven_one_high_aligned c (exitCarry E.reverse 1) v
    hc hrE hPortC (Or.inl hThird.1) rfl
  have hChead : c=14 ∧ exitCarry E.reverse 1=0 := by
    rcases hSelected with h14 | h18
    · exact ⟨h14.1,h14.2.1⟩
    · have hv18 := h18.2.2
      omega
  have hFword : F=aligned E 1 1 := by
    simp only [F,hChead.1,Nat.reduceAdd,Nat.reduceDiv]
  have hEf : exitCarry E 1=1 := by
    simpa only [hCshape,hChead.1,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hCf
  have hEne : E≠[] := by
    intro hn
    have hbad : (1:Nat)=0 := by
      simpa only [hn,List.reverse_nil,exitCarry] using hChead.2
    exact (by decide : ¬(1:Nat)=0) hbad
  have hFne : F≠[] := by
    intro hn
    have hbad : (0:Nat)=1 := by
      simpa only [hn,List.reverse_nil,exitCarry] using hThird.2
    exact (by decide : ¬(0:Nat)=1) hbad
  have hAfull : A=9::9::14::E := by
    rw [hAshape,hBshape,hCshape,hFirst.1,hSecond.1,hChead.1]
  have hGfull : G=0::0::9::F := by
    rw [hGshape,hHshape,hIshape,hFirst.2.2,hq0,hThird.1]
  have hTail : D1++[4]=phase36Scan F 0 0 := by
    have hh := congrArg List.tail hIcut
    simpa only [List.cons_append,hIshape,phase36_scan_cons,List.tail_cons,
      hThird.1,hThird.2,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hh
  exact ⟨hGword,hcut,E,F,hAfull,hGfull,hE,hEne,hF,hFne,hEf,
    hChead.2,hFword,hThird.2,hTail⟩

theorem phase34_eleven_nine_aligned_sources
    (B M T : List Nat) (m : Nat) (hB : bounded B) (hM : bounded M)
    (hBf : exitCarry B 1=1) (hMword : M=aligned B 1 1)
    (hArms : (m=2 ∧ exitCarry B.reverse 1=1) ∨
      (m=11 ∧ exitCarry B.reverse 1=0))
    (hmap : phase34AfterCell m M=(11::9::T)++[10]) :
    M=aligned B 1 1 ∧ phase34AfterCell m M=(11::9::T)++[10] ∧
    ∃ b C H,
      B=b::C ∧ M=18::H ∧ bounded C ∧ C≠[] ∧ bounded H ∧ H≠[] ∧
      exitCarry C.reverse 1=1 ∧
      ((m=2 ∧ b=18 ∧ H=aligned C 1 1 ∧ exitCarry C 1=1) ∨
       (m=11 ∧ b=8 ∧ H=aligned C 0 1 ∧ exitCarry C 0=1)) ∧
      phase34AfterCell 18 H=(9::T)++[10] := by
  have hBne : B≠[] := by
    intro hn
    have hMnil : M=[] := by
      simp only [hMword,hn,N152CarrySeparation.NeutralRunInverse.aligned,
        digits,List.reverse_nil,List.zipWith_nil_left]
    have hh := congrArg List.length hmap
    simp only [hMnil,phase34AfterCell,digits,exitCarry,List.reverse_nil,
      List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
      List.length_append,List.length_cons,List.length_nil,Nat.zero_add] at hh
    omega
  obtain ⟨b,C,hBshape⟩ := List.exists_cons_of_ne_nil hBne
  have hb : b≤18 := hB b (by rw [hBshape]; exact List.mem_cons_self)
  have hC : bounded C := fun x hx =>
    hB x (by rw [hBshape]; exact List.mem_cons_of_mem b hx)
  have hrC : exitCarry C.reverse 1≤1 := exit_bound C.reverse 1 (by decide)
    (fun x hx => hC x (List.mem_reverse.mp hx))
  let q := (b+1)%10+(b+exitCarry C.reverse 1)%10
  let H := aligned C ((b+1)/10) 1
  have hMshape : M=q::H := by
    simpa only [hBshape,aligned_cons,q,H] using hMword
  have hq : q≤18 := hM q (by rw [hMshape]; exact List.mem_cons_self)
  have hH : bounded H := fun x hx =>
    hM x (by rw [hMshape]; exact List.mem_cons_of_mem q hx)
  have hrH : exitCarry H.reverse 1≤1 := exit_bound H.reverse 1 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  have hm : m=2 ∨ m=11 := by
    rcases hArms with h2 | h11
    · exact Or.inl h2.1
    · exact Or.inr h11.1
  have hfirst :
      (q+m/10)%10+(m+(q+exitCarry H.reverse 1)/10)%10=11 := by
    simpa only [hMshape,phase34AfterCell,digits,List.reverse_cons,exit_append,
      exitCarry,List.cons_append,List.zipWith_cons_cons,List.headD_cons]
      using congrArg (fun L : List Nat => L.headD 0) hmap
  have hFirst := seven_one_first_eleven m q (exitCarry H.reverse 1)
    hm hq hrH hfirst
  have hcut : phase34AfterCell q H=(9::T)++[10] := by
    simpa only [hMshape,seven_one_phase34_cons m q H hFirst.2,
      List.cons_append,List.tail_cons] using congrArg List.tail hmap
  have hq18 : q=18 := by
    rcases hFirst.1 with h9 | h18
    · have hBhigh : exitCarry B.reverse 1=1 := by
        rcases hArms with h2 | h11
        · exact h2.2
        · omega
      have hPort : (b+exitCarry C.reverse 1)/10=1 := by
        simpa only [hBshape,List.reverse_cons,exit_append,exitCarry] using hBhigh
      have hSelected := seven_one_high_aligned b (exitCarry C.reverse 1) q
        hb hrC hPort (Or.inl h9.2.1) rfl
      have hBrow : b=14 ∧ exitCarry C.reverse 1=0 := by
        rcases hSelected with h14 | h18
        · exact ⟨h14.1,h14.2.1⟩
        · have hbad := h18.2.2
          omega
      have hHword : H=aligned C 1 1 := by
        simp only [H,hBrow.1,Nat.reduceAdd,Nat.reduceDiv]
      have hHnonzero := aligned_one_low_head_nonzero C H hC hBrow.2 hHword
      have hHne : H≠[] := by
        intro hn
        have hbad : (1:Nat)=0 := by
          simpa only [hn,List.reverse_nil,exitCarry] using h9.2.2
        exact (by decide : ¬(1:Nat)=0) hbad
      obtain ⟨v,N,hHshape⟩ := List.exists_cons_of_ne_nil hHne
      have hdiv : (v+exitCarry N.reverse 1)/10=0 := by
        simpa only [hHshape,List.reverse_cons,exit_append,exitCarry] using h9.2.2
      have hvlow : v<10 := by omega
      have hcut9 : phase34AfterCell 9 H=(9::T)++[10] := by
        simpa only [h9.2.1] using hcut
      have hh : v%10+9=9 := by
        simpa only [hHshape,phase34AfterCell,digits,List.reverse_cons,
          exit_append,exitCarry,hdiv,List.cons_append,List.zipWith_cons_cons,
          List.headD_cons,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero]
          using congrArg (fun L : List Nat => L.headD 0) hcut9
      have hv0 : v=0 := by
        rw [Nat.mod_eq_of_lt hvlow] at hh
        omega
      have hHead0 : H.headD 0=0 := by
        simp only [hHshape,List.headD_cons,hv0]
      exact False.elim (hHnonzero hHead0)
    · exact h18
  have hTail : phase34AfterCell 18 H=(9::T)++[10] := by
    simpa only [hq18] using hcut
  have hHne : H≠[] := by
    intro hn
    have hh := congrArg List.length hTail
    simp only [hn,phase34AfterCell,digits,exitCarry,List.reverse_nil,
      List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
      List.length_append,List.length_cons,List.length_nil,Nat.zero_add] at hh
    omega
  have hCne : C≠[] := by
    intro hn
    have hnil : H=[] := by
      simp only [H,hn,N152CarrySeparation.NeutralRunInverse.aligned,
        digits,List.reverse_nil,List.zipWith_nil_left]
    exact hHne hnil
  have hRows :
      exitCarry C.reverse 1=1 ∧
      ((m=2 ∧ b=18 ∧ H=aligned C 1 1 ∧ exitCarry C 1=1) ∨
       (m=11 ∧ b=8 ∧ H=aligned C 0 1 ∧ exitCarry C 0=1)) := by
    rcases hArms with h2 | h11
    · have hPort : (b+exitCarry C.reverse 1)/10=1 := by
        simpa only [hBshape,List.reverse_cons,exit_append,exitCarry] using h2.2
      have hSelected := seven_one_high_aligned b (exitCarry C.reverse 1) q
        hb hrC hPort (Or.inr hq18) rfl
      have hBrow : b=18 ∧ exitCarry C.reverse 1=1 := by
        rcases hSelected with h14 | h18
        · have hbad := h14.2.2
          omega
        · exact ⟨h18.1,h18.2.1⟩
      have hHword : H=aligned C 1 1 := by
        simp only [H,hBrow.1,Nat.reduceAdd,Nat.reduceDiv]
      have hCf : exitCarry C 1=1 := by
        simpa only [hBshape,hBrow.1,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hBf
      exact ⟨hBrow.2,Or.inl ⟨h2.1,hBrow.1,hHword,hCf⟩⟩
    · have hPort : (b+exitCarry C.reverse 1)/10=0 := by
        simpa only [hBshape,List.reverse_cons,exit_append,exitCarry] using h11.2
      have hBrow := seven_one_low_eighteen b (exitCarry C.reverse 1) hb hrC
        hPort (by simpa only [q] using hq18)
      have hHword : H=aligned C 0 1 := by
        simp only [H,hBrow.1,Nat.reduceAdd,Nat.reduceDiv]
      have hCf : exitCarry C 0=1 := by
        simpa only [hBshape,hBrow.1,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hBf
      exact ⟨hBrow.2,Or.inr ⟨h11.1,hBrow.1,hHword,hCf⟩⟩
  have hMfull : M=18::H := by simpa only [hq18] using hMshape
  exact ⟨hMword,hmap,b,C,H,hBshape,hMfull,hC,hCne,hH,hHne,hRows.1,hRows.2,hTail⟩

abbrev SevenOneZeroBackwardTrace (Q : Nat → List Nat) (W : List Nat) : Prop :=
  SevenEarlierActualTrace Q 1 W ∧
    ((Q 37).tail.tail.tail.tail.tail.headD 0=0 →
      ∃ (z m b : Nat) (B M C H E F D1 V : List Nat),
        Phase37FourCellOpeningTrace Q (3::0::10::D1) ∧
        FourCellOpeningSources (z::B) (m::M) (2::11::9::9::14::E)
          (Q 36) (3::0::10::D1) ∧
        Q 33=12::9::z::b::C ∧ Q 34=5::0::m::18::H ∧
        Q 35=7::5::2::11::9::9::14::E ∧
        Q 36=14::10::5::3::0::0::9::F ∧
        Q 37=8::6::6::8::3::0::10::D1 ∧
        Q 38=(12::12::16::6::1::0::V)++[8] ∧
        Q 39=11::6::10::13::7::1::W ∧
        B=b::C ∧ M=18::H ∧ M=aligned B 1 1 ∧
        bounded B ∧ bounded M ∧ bounded C ∧ bounded H ∧
        bounded E ∧ bounded F ∧ bounded D1 ∧ bounded V ∧
        C≠[] ∧ H≠[] ∧ E≠[] ∧ F≠[] ∧ D1≠[] ∧
        exitCarry E 1=1 ∧ exitCarry E.reverse 1=0 ∧
        F=aligned E 1 1 ∧ exitCarry F.reverse 0=1 ∧
        exitCarry D1 1=0 ∧ exitCarry D1.reverse 0=0 ∧ V=aligned D1 1 0 ∧
        ((z=10 ∧ m=2 ∧ b=18 ∧ exitCarry B.reverse 1=1 ∧
            exitCarry C.reverse 1=1 ∧ H=aligned C 1 1 ∧ exitCarry C 1=1) ∨
         (z=15 ∧ m=11 ∧ b=8 ∧ exitCarry B.reverse 1=0 ∧
            exitCarry C.reverse 1=1 ∧ H=aligned C 0 1 ∧ exitCarry C 0=1)) ∧
        phase34AfterCell m M=(11::9::9::14::E)++[10] ∧
        phase34AfterCell 18 H=(9::9::14::E)++[10] ∧
        D1++[4]=phase36Scan F 0 0 ∧
        W=phase38Scan V 0 (exitCarry V.reverse 0))

theorem phase39_seven_one_earlier_zero_sources
    (Q : Nat → List Nat) (W : List Nat)
    (hKeep : SevenEarlierActualTrace Q 1 W) :
    SevenOneZeroBackwardTrace Q W := by
  refine ⟨hKeep,?_⟩
  intro hActualZero
  obtain ⟨hCoupled,d,c,a,b0,D,R,T,S,hQ37,hQ38,hQ39,hU,hT,hS,hD,hR,
    hTf,hTr,hTfull,hSfull,hSword,hKeep36,hKeep38,hFour,hDne,hRne,
    hRword,hUpper,hThree,hcut⟩ := hKeep
  have ha0 : a=0 := by
    simpa only [hQ37,hTfull,List.tail_cons,List.headD_cons] using hActualZero
  have hZero : d=3 ∧ c=6 ∧ b0=1 ∧ exitCarry D.reverse 0=1 := by
    rcases hThree with h0 | h5 | h10
    · exact ⟨h0.1,h0.2.1,h0.2.2.2.1,h0.2.2.2.2⟩
    · have hbad := h5.2.2.1
      omega
    · have hbad := h10.2.2.1
      omega
  have hRword0 : R=aligned D 0 0 := by
    simpa only [ha0,Nat.reduceDiv] using hRword
  have hrR : exitCarry R.reverse 0≤1 := exit_bound R.reverse 0 (by decide)
    (fun x hx => hR x (List.mem_reverse.mp hx))
  have hpad : (1+exitCarry R.reverse 0)%10=1+exitCarry R.reverse 0 :=
    Nat.mod_eq_of_lt (by omega)
  have hMap : phase38Scan R 0 (1+exitCarry R.reverse 0)=1::W := by
    simpa only [hZero.2.2.1,Nat.reduceDiv,hpad] using hcut.symm
  obtain ⟨hSavedWord,hSaved38,D1,V,hDfull,hRfull,hD1,hV,hD1r,hVword,hRr,h38tail⟩ :=
    phase38_one_high_reverse_sources D R W hD hR hRne hZero.2.2.2 hRword0 hMap
  have hD1f : exitCarry D1 1=0 := by
    simpa only [hTfull,hZero.1,ha0,hDfull,exitCarry,
      Nat.reduceAdd,Nat.reduceDiv] using hTf
  have hD1ne : D1≠[] := by
    intro hn
    have hbad : (1:Nat)=0 := by simpa only [hn,exitCarry] using hD1f
    exact (by decide : ¬(1:Nat)=0) hbad
  have hSavedFour : Phase37FourCellOpeningTrace Q (3::0::10::D1) := by
    simpa only [hZero.1,ha0,hDfull] using hFour
  obtain ⟨K,L,J,h33,h34,h35,h37four,hOpen⟩ := hFour
  have hSavedOpen := hOpen
  obtain ⟨hK,hKne,hL,hJ,hU4,hKr,hKf,hJf,hJr,hLword,
    hMap34,hUword,hMap36,hDeep⟩ := hOpen
  obtain ⟨z,m,B,M,A,G,hKshape,hLshape,hJshape,hB,hM,hA,hAne,
    hMword,hBf,hOldRows,hAf,hAr,hMap34deep,hUshape,hGword,hG,hGne,hTailCut⟩ := hDeep
  have h36full : (3::0::10::D1)++[4]=phase36Scan G 0 (3+exitCarry G.reverse 0) := by
    simpa only [hZero.1,ha0,hDfull] using hTailCut
  obtain ⟨hSavedAligned,hSaved36,E,F,hAfull,hGfull,hE,hEne,hF,hFne,
    hEf,hEr,hFword,hFr,h36tail⟩ :=
    phase36_three_zero_ten_aligned_sources A G D1 hA hAne hG hAf hAr hGword h36full
  have h34full : phase34AfterCell m M=(11::9::9::14::E)++[10] := by
    simpa only [hAfull] using hMap34deep
  have hArms : (m=2 ∧ exitCarry B.reverse 1=1) ∨
      (m=11 ∧ exitCarry B.reverse 1=0) := by
    rcases hOldRows with h10 | h15
    · exact Or.inl ⟨h10.2.1,h10.2.2.1⟩
    · exact Or.inr ⟨h15.2.1,h15.2.2.1⟩
  obtain ⟨hSavedM,hSaved34,b,C,H,hBfull,hMfull,hC,hCne,hH,hHne,
    hCr,hNewRows,h34tail⟩ :=
    phase34_eleven_nine_aligned_sources B M (9::14::E) m
      hB hM hBf hMword hArms h34full
  have hBoth :
      (z=10 ∧ m=2 ∧ b=18 ∧ exitCarry B.reverse 1=1 ∧
        exitCarry C.reverse 1=1 ∧ H=aligned C 1 1 ∧ exitCarry C 1=1) ∨
      (z=15 ∧ m=11 ∧ b=8 ∧ exitCarry B.reverse 1=0 ∧
        exitCarry C.reverse 1=1 ∧ H=aligned C 0 1 ∧ exitCarry C 0=1) := by
    rcases hOldRows with h10 | h15
    · rcases hNewRows with h18 | h8
      · exact Or.inl ⟨h10.1,h10.2.1,h18.2.1,h10.2.2.1,
          hCr,h18.2.2.1,h18.2.2.2⟩
      · omega
    · rcases hNewRows with h18 | h8
      · omega
      · exact Or.inr ⟨h15.1,h15.2.1,h8.2.1,h15.2.2.1,
          hCr,h8.2.2.1,h8.2.2.2⟩
  have hWhole : FourCellOpeningSources (z::B) (m::M) (2::11::9::9::14::E)
      (Q 36) (3::0::10::D1) := by
    simpa only [hKshape,hLshape,hJshape,hAfull,hZero.1,ha0,hDfull]
      using hSavedOpen
  have hActual33 : Q 33=12::9::z::b::C := by
    simpa only [hKshape,hBfull] using h33
  have hActual34 : Q 34=5::0::m::18::H := by
    simpa only [hLshape,hMfull] using h34
  have hActual35 : Q 35=7::5::2::11::9::9::14::E := by
    simpa only [hJshape,hAfull] using h35
  have hActual36 : Q 36=14::10::5::3::0::0::9::F := by
    simpa only [hGfull] using hUshape
  have hActual37 : Q 37=8::6::6::8::3::0::10::D1 := by
    simpa only [hTfull,hZero.1,ha0,hDfull] using hQ37
  have hActual38 : Q 38=(12::12::16::6::1::0::V)++[8] := by
    simpa only [hSfull,hZero.2.1,hZero.2.2.1,hRfull] using hQ38
  exact ⟨z,m,b,B,M,C,H,E,F,D1,V,hSavedFour,hWhole,hActual33,hActual34,
    hActual35,hActual36,hActual37,hActual38,hQ39,hBfull,hMfull,hMword,
    hB,hM,hC,hH,hE,hF,hD1,hV,hCne,hHne,hEne,hFne,hD1ne,
    hEf,hEr,hFword,hFr,hD1f,hD1r,hVword,hBoth,h34full,h34tail,h36tail,h38tail⟩

#print axioms phase38_one_high_reverse_sources
#print axioms phase36_three_zero_ten_aligned_sources
#print axioms phase34_eleven_nine_aligned_sources
#print axioms phase39_seven_one_earlier_zero_sources

end PhaseThirtyFourThirtyEightTenThirteenSevenOneZeroSources
end UniformCapLeftTailDynamics
