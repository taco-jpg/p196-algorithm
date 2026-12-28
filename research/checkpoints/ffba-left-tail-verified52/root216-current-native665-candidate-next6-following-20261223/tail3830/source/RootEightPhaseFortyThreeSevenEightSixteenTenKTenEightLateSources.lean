import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourThirtyEightSixteenEightSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenTenKTenSources

/-! Same-word phase40/42 sources after the actual K10/output8 row.
Both complete terminal equations and each reflected carry are retained. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourSources
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenKTenSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeSevenEightSixteenTenKTenEightLateSources

theorem phase40_phase42_kten_eight_ten_sources
    (V F Z H B : List Nat)
    (hV : bounded V) (hF : bounded F) (hZ : bounded Z) (hH : bounded H)
    (hVr : exitCarry V.reverse 1=0) (hZr : exitCarry Z.reverse 1=1)
    (hFword : F=N152CarrySeparation.NeutralRunInverse.aligned V 0 1)
    (hHword : H=N152CarrySeparation.NeutralRunInverse.aligned Z 1 1)
    (h40 : phase40FourRemainder F 1 ((17+exitCarry F.reverse 1)%10)=Z++[10])
    (h42 : phase42EightTenRemainder H 11=(10::B)++[4]) :
    phase40FourRemainder F 1 ((17+exitCarry F.reverse 1)%10)=Z++[10] ∧
    phase42EightTenRemainder H 11=(10::B)++[4] ∧
      ∃ v f W L T K,
        V=v::W ∧ F=f::L ∧ Z=13::T ∧ H=8::K ∧
        bounded W ∧ bounded L ∧ bounded T ∧ bounded K ∧
        exitCarry T.reverse 1=1 ∧
        L=N152CarrySeparation.NeutralRunInverse.aligned W 0 1 ∧
        K=N152CarrySeparation.NeutralRunInverse.aligned T 1 1 ∧
        ((v=2 ∧ exitCarry W.reverse 1=1 ∧ f=5 ∧
          phase40FourRemainder L 0 ((5+exitCarry L.reverse 1)%10)=T++[10]) ∨
         (v=7 ∧ exitCarry W.reverse 1=0 ∧ f=14 ∧
          phase40FourRemainder L 1 ((14+exitCarry L.reverse 1)%10)=T++[10])) ∧
        phase42EightTenRemainder K 8=B++[4] := by
  refine ⟨h40,h42,?_⟩
  cases Z with
  | nil =>
    have hHnil : H=[] := by
      simpa only [N152CarrySeparation.NeutralRunInverse.aligned,digits,
        List.reverse_nil,List.zipWith_nil_left] using hHword
    have hBad : (4:Nat)=10 := by
      simpa only [hHnil,phase42EightTenRemainder,digits,exitCarry,
        List.reverse_nil,List.nil_append,List.zipWith_cons_cons,
        List.zipWith_nil_left,List.cons_append,List.headD_cons,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using
          congrArg (fun X : List Nat => X.headD 0) h42
    exact False.elim ((by decide : (4:Nat)≠10) hBad)
  | cons z T =>
    have hz : z≤18 := hZ z List.mem_cons_self
    have hT : bounded T := fun x hx => hZ x (List.mem_cons_of_mem z hx)
    have hrT : exitCarry T.reverse 1≤1 := exit_bound T.reverse 1 (by decide)
      (fun x hx => hT x (List.mem_reverse.mp hx))
    have hZsource : (z+exitCarry T.reverse 1)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hZr
    let m := (z+1)%10+(z+exitCarry T.reverse 1)%10
    let K := N152CarrySeparation.NeutralRunInverse.aligned T ((z+1)/10) 1
    have hHshape : H=m::K := by
      simpa only [aligned_cons,m,K] using hHword
    have hm : m≤18 := hH m (by rw [hHshape]; exact List.mem_cons_self)
    have hK : bounded K := fun x hx => hH x
      (by rw [hHshape]; exact List.mem_cons_of_mem m hx)
    have hrK : exitCarry K.reverse 0≤1 := exit_bound K.reverse 0 (by decide)
      (fun x hx => hK x (List.mem_reverse.mp hx))
    have hqK : (m+exitCarry K.reverse 0)/10≤1 := by omega
    have hPadK : (11+(m+exitCarry K.reverse 0)/10)%10=
        1+(m+exitCarry K.reverse 0)/10 := by omega
    have h42head : (m+1)%10+(11+(m+exitCarry K.reverse 0)/10)%10=10 := by
      simpa only [hHshape,phase42EightTenRemainder,digits,
        List.reverse_cons,exit_append,exitCarry,List.cons_append,
        List.zipWith_cons_cons,List.headD_cons,Nat.reduceAdd,Nat.reduceDiv] using
          congrArg (fun X : List Nat => X.headD 0) h42
    rw [hPadK] at h42head
    have hmSet : m=8 ∨ m=17 := by
      have hBits : (m+exitCarry K.reverse 0)/10=0 ∨
          (m+exitCarry K.reverse 0)/10=1 := by omega
      rcases hBits with h0 | h1
      · left; omega
      · right; omega
    have hLinear := nine_eight_aligned_linear z (exitCarry T.reverse 1)
      hz hrT hZsource
    have hZrows : (z=13 ∧ exitCarry T.reverse 1=1 ∧ m=8) ∨
        (z=18 ∧ exitCarry T.reverse 1=0 ∧ m=17) := by
      rcases hLinear with h9 | hHigh
      · have hm0 : m=0 := by simpa only [m,Nat.add_comm] using h9.2.2
        rcases hmSet with h8 | h17 <;> omega
      · have he : m=2*z+exitCarry T.reverse 1-19 := by
          simpa only [m,Nat.add_comm] using hHigh.2
        have hz10 := hHigh.1
        rcases hmSet with h8 | h17
        · left; exact ⟨by omega,by omega,h8⟩
        · right; exact ⟨by omega,by omega,h17⟩
    cases V with
    | nil =>
      have hFnil : F=[] := by
        simpa only [N152CarrySeparation.NeutralRunInverse.aligned,digits,
          List.reverse_nil,List.zipWith_nil_left] using hFword
      have hBad : ([] : List Nat)=T++[10] := by
        simpa only [hFnil,phase40FourRemainder,digits,exitCarry,
          List.reverse_nil,List.nil_append,List.zipWith_cons_cons,
          List.zipWith_nil_left,List.cons_append,List.tail_cons] using
            congrArg List.tail h40
      have hLen := congrArg List.length hBad
      simp only [List.length_append,List.length_cons,List.length_nil] at hLen
      omega
    | cons v W =>
      have hv : v≤18 := hV v List.mem_cons_self
      have hW : bounded W := fun x hx => hV x (List.mem_cons_of_mem v hx)
      have hrW : exitCarry W.reverse 1≤1 := exit_bound W.reverse 1 (by decide)
        (fun x hx => hW x (List.mem_reverse.mp hx))
      have hVsource : (v+exitCarry W.reverse 1)/10=0 := by
        simpa only [List.reverse_cons,exit_append,exitCarry] using hVr
      have hv9 : v≤9 := by omega
      let f := v%10+(v+exitCarry W.reverse 1)%10
      let L := N152CarrySeparation.NeutralRunInverse.aligned W (v/10) 1
      have hFshape : F=f::L := by
        simpa only [aligned_cons,Nat.add_zero,f,L] using hFword
      have hf : f≤18 := hF f (by rw [hFshape]; exact List.mem_cons_self)
      have hL : bounded L := fun x hx => hF x
        (by rw [hFshape]; exact List.mem_cons_of_mem f hx)
      have hrL : exitCarry L.reverse 1≤1 := exit_bound L.reverse 1 (by decide)
        (fun x hx => hL x (List.mem_reverse.mp hx))
      have hqL : (f+exitCarry L.reverse 1)/10≤1 := by omega
      have hPadL : (17+(f+exitCarry L.reverse 1)/10)%10=
          7+(f+exitCarry L.reverse 1)/10 := by omega
      have h40head : (f+1)%10+(17+(f+exitCarry L.reverse 1)/10)%10=z := by
        simpa only [hFshape,phase40_four_remainder_cons,
          List.reverse_cons,exit_append,exitCarry,List.cons_append,List.headD_cons]
          using congrArg (fun X : List Nat => X.headD 0) h40
      rw [hPadL] at h40head
      have hDigit : (f+1)%10<10 := Nat.mod_lt _ (by decide)
      have hz17 : z≤17 := by omega
      have hSelectedZ : z=13 ∧ exitCarry T.reverse 1=1 ∧ m=8 := by
        rcases hZrows with h13 | h18
        · exact h13
        · have hz18 := h18.1
          omega
      rcases hSelectedZ with ⟨hz13,hTr,hm8⟩
      have hfSet : f=5 ∨ f=14 := by
        have hBits : (f+exitCarry L.reverse 1)/10=0 ∨
            (f+exitCarry L.reverse 1)/10=1 := by omega
        rcases hBits with h0 | h1
        · left; omega
        · right; omega
      have hvm : v%10=v := Nat.mod_eq_of_lt (by omega)
      have hvrm : (v+exitCarry W.reverse 1)%10=v+exitCarry W.reverse 1 :=
        Nat.mod_eq_of_lt (by omega)
      have hfLinear : f=2*v+exitCarry W.reverse 1 := by
        simp only [f,hvm,hvrm]
        omega
      have hvd : v/10=0 := Nat.div_eq_of_lt (by omega)
      have hLword : L=N152CarrySeparation.NeutralRunInverse.aligned W 0 1 := by
        simp only [L,hvd]
      have hKword : K=N152CarrySeparation.NeutralRunInverse.aligned T 1 1 := by
        simp only [K,hz13,Nat.reduceAdd,Nat.reduceDiv]
      have hH8 : H=8::K := by simpa only [hm8] using hHshape
      have h40cut : phase40FourRemainder L ((f+1)/10)
          ((f+exitCarry L.reverse 1)%10)=T++[10] := by
        simpa only [hFshape,phase40_four_remainder_cons,List.cons_append,
          List.tail_cons] using congrArg List.tail h40
      have h42cut : phase42EightTenRemainder K 8=B++[4] := by
        have hFull : paddedScan H 1 0 ((11+exitCarry H.reverse 0)%10) 2=
            (10::B)++[4] := h42
        change paddedScan K 0 0 ((8+exitCarry K.reverse 0)%10) 2=B++[4]
        simpa only [hH8,padded_scan_cons,List.cons_append,List.tail_cons,
          Nat.reduceAdd,Nat.reduceDiv] using congrArg List.tail hFull
      refine ⟨v,f,W,L,T,K,rfl,hFshape,by simpa only [hz13],hH8,
        hW,hL,hT,hK,hTr,hLword,hKword,?_,h42cut⟩
      rcases hfSet with hf5 | hf14
      · have hv2 : v=2 := by omega
        have hr1 : exitCarry W.reverse 1=1 := by omega
        exact Or.inl ⟨hv2,hr1,hf5,by
          simpa only [hf5,Nat.reduceAdd,Nat.reduceDiv] using h40cut⟩
      · have hv7 : v=7 := by omega
        have hr0 : exitCarry W.reverse 1=0 := by omega
        exact Or.inr ⟨hv7,hr0,hf14,by
          simpa only [hf14,Nat.reduceAdd,Nat.reduceDiv] using h40cut⟩

#print axioms phase40_phase42_kten_eight_ten_sources

end PhaseFortyThreeSevenEightSixteenTenKTenEightLateSources
end UniformCapLeftTailDynamics
