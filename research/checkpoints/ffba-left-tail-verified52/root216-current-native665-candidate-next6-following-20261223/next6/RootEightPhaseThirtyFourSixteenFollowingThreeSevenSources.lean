import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourSixteenSevenAlignedSources

/-! SAME-word source restrictions for actual residual heads3/7.
The first theorem uses the existing phase32 upper11 as an explicit
raw input. Whole phase34 residual equations remain in each conclusion.
SOURCE_ONLY_UNCOMPILED: author/API, actual attachment and native pending. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyFourSixteenFollowingThreeSevenSources

theorem low_three_seven_source_eleven
    (A J E : List Nat) (c : Nat)
    (hA : bounded A) (hJ : bounded J)
    (hAr : exitCarry A.reverse 1=1) (hUpper : A.headD 0≤11)
    (hJword : J=N152CarrySeparation.NeutralRunInverse.aligned A 1 1)
    (hc : c=3 ∨ c=7)
    (hmap : paddedScan J 0 1 (exitCarry J.reverse 1) 4=(c::E)++[10]) :
    paddedScan J 0 1 (exitCarry J.reverse 1) 4=(c::E)++[10] ∧
      c=3 ∧ ∃ B F, A=11::B ∧ J=3::F ∧ bounded B ∧ bounded F ∧
        exitCarry B.reverse 1=0 ∧
        F=N152CarrySeparation.NeutralRunInverse.aligned B 1 1 ∧
        paddedScan F 0 1 ((3+exitCarry F.reverse 1)%10) 4=E++[10] := by
  refine ⟨hmap,?_⟩
  cases A with
  | nil =>
    have hJnil : J=[] := by
      simpa only [N152CarrySeparation.NeutralRunInverse.aligned,digits,
        List.reverse_nil,List.zipWith_nil_left] using hJword
    have hlen := congrArg List.length hmap
    simp only [hJnil,padded_scan_length,List.length_nil,List.length_cons,
      List.length_append] at hlen
    omega
  | cons a B =>
    have ha : a≤18 := hA a List.mem_cons_self
    have ha11 : a≤11 := by simpa only [List.headD_cons] using hUpper
    have hB : bounded B := fun x hx => hA x (List.mem_cons_of_mem a hx)
    have hr : exitCarry B.reverse 1≤1 := exit_bound B.reverse 1 (by decide)
      (fun x hx => hB x (List.mem_reverse.mp hx))
    have hSource : (a+exitCarry B.reverse 1)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hAr
    let j := (a+1)%10+(a+exitCarry B.reverse 1)%10
    let F := N152CarrySeparation.NeutralRunInverse.aligned B ((a+1)/10) 1
    have hJshape : J=j::F := by
      simpa only [aligned_cons,j,F] using hJword
    have hLinear := nine_eight_aligned_linear a (exitCarry B.reverse 1)
      ha hr hSource
    have hj4 : j≤4 := by
      rcases hLinear with h9 | hHigh
      · have hj0 : j=0 := by simpa only [j,Nat.add_comm] using h9.2.2
        omega
      · have he : j=2*a+exitCarry B.reverse 1-19 := by
          simpa only [j,Nat.add_comm] using hHigh.2
        have ha10 := hHigh.1
        omega
    have hF : bounded F := fun x hx => hJ x
      (by rw [hJshape]; exact List.mem_cons_of_mem j hx)
    have hs : exitCarry F.reverse 1≤1 := exit_bound F.reverse 1 (by decide)
      (fun x hx => hF x (List.mem_reverse.mp hx))
    have hq : (j+exitCarry F.reverse 1)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : j%10=j := Nat.mod_eq_of_lt (by omega)
    have hHead : j=c := by
      simpa only [hJshape,padded_scan_cons,List.cons_append,List.headD_cons,
        List.reverse_cons,exit_append,exitCarry,Nat.add_zero,hq,hm] using
          congrArg (fun L : List Nat => L.headD 0) hmap
    have hc3 : c=3 := by rcases hc with h3 | h7 <;> omega
    have hj3 : j=3 := by omega
    have hFixed : a=11 ∧ exitCarry B.reverse 1=0 := by
      rcases hLinear with h9 | hHigh
      · have hj0 : j=0 := by simpa only [j,Nat.add_comm] using h9.2.2
        omega
      · have he : j=2*a+exitCarry B.reverse 1-19 := by
          simpa only [j,Nat.add_comm] using hHigh.2
        have ha10 := hHigh.1
        exact ⟨by omega,by omega⟩
    have hFword : F=N152CarrySeparation.NeutralRunInverse.aligned B 1 1 := by
      simp only [F,hFixed.1,Nat.reduceAdd,Nat.reduceDiv]
    have hTail : paddedScan F 0 1 ((3+exitCarry F.reverse 1)%10) 4=E++[10] := by
      simpa only [hJshape,padded_scan_cons,List.cons_append,List.tail_cons,
        Nat.add_zero,hj3,Nat.reduceDiv] using congrArg List.tail hmap
    exact ⟨hc3,B,F,by simpa only [hFixed.1],
      by simpa only [hj3] using hJshape,hB,hF,hFixed.2,hFword,hTail⟩

theorem high_three_seven_sources
    (A J E : List Nat) (c : Nat)
    (hA : bounded A) (hJ : bounded J)
    (hAr : exitCarry A.reverse 1=0) (hJr : exitCarry J.reverse 1=1)
    (hJword : J=N152CarrySeparation.NeutralRunInverse.aligned A 1 1)
    (hc : c=3 ∨ c=7)
    (hmap : paddedScan J 1 1 0 4=(c::E)++[10]) :
    paddedScan J 1 1 0 4=(c::E)++[10] ∧
      ∃ a j B F, A=a::B ∧ J=j::F ∧ bounded B ∧ bounded F ∧
        exitCarry B.reverse 1=1 ∧
        F=N152CarrySeparation.NeutralRunInverse.aligned B 0 1 ∧
        ((c=3 ∧ a=5 ∧ j=12) ∨ (c=7 ∧ a=7 ∧ j=16)) ∧
        paddedScan F 1 1 ((j+exitCarry F.reverse 1)%10) 4=E++[10] := by
  refine ⟨hmap,?_⟩
  cases A with
  | nil =>
    have hJnil : J=[] := by
      simpa only [N152CarrySeparation.NeutralRunInverse.aligned,digits,
        List.reverse_nil,List.zipWith_nil_left] using hJword
    have hlen := congrArg List.length hmap
    simp only [hJnil,padded_scan_length,List.length_nil,List.length_cons,
      List.length_append] at hlen
    omega
  | cons a B =>
    have ha : a≤18 := hA a List.mem_cons_self
    have hB : bounded B := fun x hx => hA x (List.mem_cons_of_mem a hx)
    have hr : exitCarry B.reverse 1≤1 := exit_bound B.reverse 1 (by decide)
      (fun x hx => hB x (List.mem_reverse.mp hx))
    have hSource : (a+exitCarry B.reverse 1)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hAr
    have ha9 : a≤9 := by omega
    let j := (a+1)%10+(a+exitCarry B.reverse 1)%10
    let F := N152CarrySeparation.NeutralRunInverse.aligned B ((a+1)/10) 1
    have hJshape : J=j::F := by
      simpa only [aligned_cons,j,F] using hJword
    have hj : j≤18 := hJ j (by rw [hJshape]; exact List.mem_cons_self)
    have hF : bounded F := fun x hx => hJ x
      (by rw [hJshape]; exact List.mem_cons_of_mem j hx)
    have hs : exitCarry F.reverse 1≤1 := exit_bound F.reverse 1 (by decide)
      (fun x hx => hF x (List.mem_reverse.mp hx))
    have hOut : (j+exitCarry F.reverse 1)/10=1 := by
      simpa only [hJshape,List.reverse_cons,exit_append,exitCarry] using hJr
    have hHead : (j+1)%10=c := by
      simpa only [hJshape,padded_scan_cons,List.cons_append,List.headD_cons,
        Nat.add_zero] using congrArg (fun L : List Nat => L.headD 0) hmap
    have ha8 : a≤8 := by
      by_cases h9 : a=9
      · have hr0 : exitCarry B.reverse 1=0 := by omega
        have hj9 : j=9 := by simp only [j,h9,hr0,Nat.reduceAdd,Nat.reduceMod]
        rw [hj9] at hHead
        simp only [Nat.reduceAdd,Nat.reduceMod] at hHead
        rcases hc with h3 | h7 <;> omega
      · omega
    have hm : (a+1)%10=a+1 := Nat.mod_eq_of_lt (by omega)
    have hmr : (a+exitCarry B.reverse 1)%10=a+exitCarry B.reverse 1 :=
      Nat.mod_eq_of_lt (by omega)
    have hLinear : j=2*a+1+exitCarry B.reverse 1 := by
      simp only [j,hm,hmr]
      omega
    have hRows : (c=3 ∧ a=5 ∧ j=12) ∨ (c=7 ∧ a=7 ∧ j=16) := by
      rcases hc with h3 | h7
      · have hj12 : j=12 := by omega
        left; exact ⟨h3,by omega,hj12⟩
      · have hj16 : j=16 := by omega
        right; exact ⟨h7,by omega,hj16⟩
    have hBr : exitCarry B.reverse 1=1 := by
      rcases hRows with ⟨hc3,ha5,hj12⟩ | ⟨hc7,ha7,hj16⟩ <;> omega
    have hFword : F=N152CarrySeparation.NeutralRunInverse.aligned B 0 1 := by
      have haq : (a+1)/10=0 := Nat.div_eq_of_lt (by omega)
      simp only [F,haq]
    have hjq : (j+1)/10=1 := by
      rcases hRows with ⟨hc3,ha5,hj12⟩ | ⟨hc7,ha7,hj16⟩ <;> omega
    have hTail : paddedScan F 1 1 ((j+exitCarry F.reverse 1)%10) 4=E++[10] := by
      simpa only [hJshape,padded_scan_cons,List.cons_append,List.tail_cons,hjq]
        using congrArg List.tail hmap
    exact ⟨a,j,B,F,rfl,hJshape,hB,hF,hBr,hFword,hRows,hTail⟩

#print axioms low_three_seven_source_eleven
#print axioms high_three_seven_sources

end PhaseThirtyFourSixteenFollowingThreeSevenSources
end UniformCapLeftTailDynamics
