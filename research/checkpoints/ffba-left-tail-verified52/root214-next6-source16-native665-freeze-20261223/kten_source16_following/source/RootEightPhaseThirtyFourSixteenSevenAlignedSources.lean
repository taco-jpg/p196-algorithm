import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourThirtyEightSixteenEightSources

/-! Exact aligned phase34 sources of the complete output16,7.
The source9 branch below is a residual coefficient, not the excluded
phase35 source9. Both true next low inlets0/1 remain explicit. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyFiveOnePullback PhaseFourteenThirtySmallOnePrefixInverse
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyFourSixteenSevenAlignedSources

theorem phase34_sixteen_seven_aligned_sources
    (S X C : List Nat) (hS : bounded S) (hX : bounded X)
    (hSr : exitCarry S.reverse 1=1)
    (hXword : X=N152CarrySeparation.NeutralRunInverse.aligned S 1 1)
    (h34 : phase34AfterCell 18 X=(16::7::C)++[10]) :
    phase34AfterCell 18 X=(16::7::C)++[10] ∧
      ∃ t w A J,
        S=17::t::A ∧ X=16::w::J ∧ bounded A ∧ bounded J ∧
        J=N152CarrySeparation.NeutralRunInverse.aligned A 1 1 ∧
        ((t=9 ∧ w=0 ∧ exitCarry A.reverse 1=1 ∧
          paddedScan J 0 1 (exitCarry J.reverse 1) 4=C++[10]) ∨
         (t=14 ∧ w=9 ∧ exitCarry A.reverse 1=0 ∧
          exitCarry J.reverse 1=1 ∧
          paddedScan J 1 1 0 4=C++[10])) := by
  refine ⟨h34,?_⟩
  cases S with
  | nil =>
    have hXnil : X=[] := by
      simpa only [N152CarrySeparation.NeutralRunInverse.aligned,digits,
        List.reverse_nil,List.zipWith_nil_left] using hXword
    have hbad : ([] : List Nat)=(7::C)++[10] := by
      simpa only [hXnil,phase34AfterCell,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        List.cons_append,List.tail_cons] using congrArg List.tail h34
    have hlen := congrArg List.length hbad
    simp only [List.length_append,List.length_cons,List.length_nil] at hlen
    omega
  | cons s T =>
    have hs : s≤18 := hS s List.mem_cons_self
    have hT : bounded T := fun a ha => hS a (List.mem_cons_of_mem s ha)
    have hrT : exitCarry T.reverse 1≤1 := exit_bound T.reverse 1 (by decide)
      (fun a ha => hT a (List.mem_reverse.mp ha))
    have hSource : (s+exitCarry T.reverse 1)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hSr
    let x := (s+1)%10+(s+exitCarry T.reverse 1)%10
    let Y := N152CarrySeparation.NeutralRunInverse.aligned T ((s+1)/10) 1
    have hXshape : X=x::Y := by
      simpa only [aligned_cons,x,Y] using hXword
    have hx : x≤18 := hX x (by rw [hXshape]; exact List.mem_cons_self)
    have hY : bounded Y := fun a ha => hX a
      (by rw [hXshape]; exact List.mem_cons_of_mem x ha)
    have hrY : exitCarry Y.reverse 1≤1 := exit_bound Y.reverse 1 (by decide)
      (fun a ha => hY a (List.mem_reverse.mp ha))
    have hq : (x+exitCarry Y.reverse 1)/10≤1 := by omega
    have hpad : (18+(x+exitCarry Y.reverse 1)/10)%10=
        8+(x+exitCarry Y.reverse 1)/10 := by omega
    have hHead : (x+1)%10+(18+(x+exitCarry Y.reverse 1)/10)%10=16 := by
      simpa only [hXshape,phase34AfterCell,digits,Nat.reduceDiv,
        List.reverse_cons,exit_append,exitCarry,List.cons_append,
        List.zipWith_cons_cons,List.headD_cons] using
          congrArg (fun W : List Nat => W.headD 0) h34
    rw [hpad] at hHead
    have hxCases : x=7 ∨ x=16 := by
      have hb : (x+exitCarry Y.reverse 1)/10=0 ∨
          (x+exitCarry Y.reverse 1)/10=1 := by omega
      rcases hb with h0 | h1
      · left; omega
      · right; omega
    have hLinear := nine_eight_aligned_linear s (exitCarry T.reverse 1)
      hs hrT hSource
    have hSources : (s=13 ∧ exitCarry T.reverse 1=0 ∧ x=7) ∨
        (s=17 ∧ exitCarry T.reverse 1=1 ∧ x=16) := by
      rcases hLinear with h9 | hHigh
      · have hx0 : x=0 := by simpa only [x,Nat.add_comm] using h9.2.2
        rcases hxCases with h7 | h16 <;> omega
      · have he : x=2*s+exitCarry T.reverse 1-19 := by
          simpa only [x,Nat.add_comm] using hHigh.2
        have hs10 := hHigh.1
        rcases hxCases with hx7 | hx16
        · left; exact ⟨by omega,by omega,hx7⟩
        · right; exact ⟨by omega,by omega,hx16⟩
    have hYword : Y=N152CarrySeparation.NeutralRunInverse.aligned T 1 1 := by
      rcases hSources with ⟨hs13,hr0,hx7⟩ | ⟨hs17,hr1,hx16⟩
      · simp only [Y,hs13,Nat.reduceAdd,Nat.reduceDiv]
      · simp only [Y,hs17,Nat.reduceAdd,Nat.reduceDiv]
    have hScan : phase34AfterCell 18 X=
        paddedScan X 1 1 ((18+exitCarry X.reverse 1)%10) 4 := by
      rfl
    have hFull := hScan.symm.trans h34
    rw [hXshape,padded_scan_cons] at hFull
    have hTail : paddedScan Y ((x+1)/10) 1
        ((x+exitCarry Y.reverse 1)%10) 4=(7::C)++[10] :=
      (List.cons.inj hFull).2
    cases T with
    | nil =>
      have hYnil : Y=[] := by
        simpa only [N152CarrySeparation.NeutralRunInverse.aligned,digits,
          List.reverse_nil,List.zipWith_nil_left] using hYword
      have hbad : ([] : List Nat)=C++[10] := by
        simpa only [hYnil,paddedScan,digits,exitCarry,List.reverse_nil,
          List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
          List.cons_append,List.tail_cons] using congrArg List.tail hTail
      have hlen := congrArg List.length hbad
      simp only [List.length_append,List.length_cons,List.length_nil] at hlen
      omega
    | cons t A =>
      have ht : t≤18 := hT t List.mem_cons_self
      have hA : bounded A := fun a ha => hT a (List.mem_cons_of_mem t ha)
      have hrA : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
        (fun a ha => hA a (List.mem_reverse.mp ha))
      let w := (t+1)%10+(t+exitCarry A.reverse 1)%10
      let J := N152CarrySeparation.NeutralRunInverse.aligned A ((t+1)/10) 1
      have hYshape : Y=w::J := by
        simpa only [aligned_cons,w,J] using hYword
      have hw : w≤18 := hY w (by rw [hYshape]; exact List.mem_cons_self)
      have hJ : bounded J := fun a ha => hY a
        (by rw [hYshape]; exact List.mem_cons_of_mem w ha)
      have hrJ : exitCarry J.reverse 1≤1 := exit_bound J.reverse 1 (by decide)
        (fun a ha => hJ a (List.mem_reverse.mp ha))
      have hwq : (w+exitCarry J.reverse 1)/10≤1 := by omega
      have hSecond : (w+(x+1)/10)%10+
          (x+(w+exitCarry J.reverse 1)/10)%10=7 := by
        simpa only [hYshape,padded_scan_cons,List.cons_append,List.headD_cons,
          List.reverse_cons,exit_append,exitCarry] using
            congrArg (fun W : List Nat => W.headD 0) hTail
      have hResidual : paddedScan J ((w+(x+1)/10)/10) 1
          ((w+exitCarry J.reverse 1)%10) 4=C++[10] := by
        simpa only [hYshape,padded_scan_cons,List.cons_append,List.tail_cons]
          using congrArg List.tail hTail
      rcases hSources with ⟨hs13,hTr0,hx7⟩ | ⟨hs17,hTr1,hx16⟩
      · have hpad7 : (7+(w+exitCarry J.reverse 1)/10)%10=
            7+(w+exitCarry J.reverse 1)/10 := by omega
        rw [hx7] at hSecond
        simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero,hpad7] at hSecond
        have hw0 : w=0 := by omega
        have htZero : (t+exitCarry A.reverse 1)/10=0 := by
          simpa only [List.reverse_cons,exit_append,exitCarry] using hTr0
        have ht9 : t≤9 := by omega
        by_cases htEq : t=9
        · have hr0 : exitCarry A.reverse 1=0 := by omega
          have hw9 : w=9 := by
            simp only [w,htEq,hr0,Nat.reduceAdd,Nat.reduceMod]
          omega
        · have ht8 : t≤8 := by omega
          have hm : (t+1)%10=t+1 := Nat.mod_eq_of_lt (by omega)
          have hmr : (t+exitCarry A.reverse 1)%10=t+exitCarry A.reverse 1 :=
            Nat.mod_eq_of_lt (by omega)
          have hwPos : w=2*t+1+exitCarry A.reverse 1 := by
            simp only [w,hm,hmr]
            omega
          omega
      · have hpad6 : (16+(w+exitCarry J.reverse 1)/10)%10=
            6+(w+exitCarry J.reverse 1)/10 := by omega
        rw [hx16] at hSecond
        simp only [Nat.reduceAdd,Nat.reduceDiv,hpad6] at hSecond
        have hW : (w=0 ∧ (w+exitCarry J.reverse 1)/10=0) ∨
            (w=9 ∧ (w+exitCarry J.reverse 1)/10=1) := by
          have hBits : (w+exitCarry J.reverse 1)/10=0 ∨
              (w+exitCarry J.reverse 1)/10=1 := by omega
          rcases hBits with h0 | h1
          · left; exact ⟨by omega,h0⟩
          · right; exact ⟨by omega,h1⟩
        have hSourceT : (t+exitCarry A.reverse 1)/10=1 := by
          simpa only [List.reverse_cons,exit_append,exitCarry] using hTr1
        have hLinearT := nine_eight_aligned_linear t (exitCarry A.reverse 1)
          ht hrA hSourceT
        rcases hW with ⟨hw0,hq0⟩ | ⟨hw9,hq1⟩
        · have hChosen : t=9 ∧ exitCarry A.reverse 1=1 := by
            rcases hLinearT with h9 | hHigh
            · exact ⟨h9.1,h9.2.1⟩
            · have he : w=2*t+exitCarry A.reverse 1-19 := by
                simpa only [w,Nat.add_comm] using hHigh.2
              have ht10 := hHigh.1
              omega
          have hJword : J=N152CarrySeparation.NeutralRunInverse.aligned A 1 1 := by
            simp only [J,hChosen.1,Nat.reduceAdd,Nat.reduceDiv]
          have hmJ : exitCarry J.reverse 1%10=exitCarry J.reverse 1 :=
            Nat.mod_eq_of_lt (by omega)
          have hCut : paddedScan J 0 1 (exitCarry J.reverse 1) 4=C++[10] := by
            simpa only [hx16,hw0,Nat.reduceAdd,Nat.reduceDiv,Nat.zero_add,hmJ]
              using hResidual
          exact ⟨t,w,A,J,by simp only [hs17],
            by simpa only [hYshape,hx16] using hXshape,
            hA,hJ,hJword,Or.inl ⟨hChosen.1,hw0,hChosen.2,hCut⟩⟩
        · have hChosen : t=14 ∧ exitCarry A.reverse 1=0 := by
            rcases hLinearT with h9 | hHigh
            · have hwZero : w=0 := by
                simpa only [w,Nat.add_comm] using h9.2.2
              omega
            · have he : w=2*t+exitCarry A.reverse 1-19 := by
                simpa only [w,Nat.add_comm] using hHigh.2
              have ht10 := hHigh.1
              exact ⟨by omega,by omega⟩
          have hJword : J=N152CarrySeparation.NeutralRunInverse.aligned A 1 1 := by
            simp only [J,hChosen.1,Nat.reduceAdd,Nat.reduceDiv]
          have hJr : exitCarry J.reverse 1=1 := by omega
          have hCut : paddedScan J 1 1 0 4=C++[10] := by
            simpa only [hx16,hw9,hJr,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
              using hResidual
          exact ⟨t,w,A,J,by simp only [hs17],
            by simpa only [hYshape,hx16] using hXshape,
            hA,hJ,hJword,Or.inr ⟨hChosen.1,hw9,hChosen.2,hJr,hCut⟩⟩

#print axioms phase34_sixteen_seven_aligned_sources

end PhaseThirtyFourSixteenSevenAlignedSources
end UniformCapLeftTailDynamics
