import P196.UniformCapLeftTailDynamics.RootEightPhaseTenFourteenPrefix
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwelveFourteenSameWordTerminalState

/-! Unconditional complete phase10 and phase11 edges on the actual words.
The phase10 image is Q11++[10], so the existing padded embedding gives
Terminal16State (Q11++[10,13]) 6. The complete phase11 word has both
inlet1 exits equal to one, and Q12 is its exact aligned image.
The fixed-B consumer retains the entire accepted Q12--Q14 state first.
No terminal factorization of Q10, Q11, or Q12 is assumed.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseThirtyNinePrefixFilters
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwelveFourteenSameWordTerminalState
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTenTwelveSameWordTerminalState

theorem phase10_full_prefix (X Y : List Nat)
    (h : Accept (leftFrame (tableFrame 10) 1 5 10)
      (X++[14,14]) (Y++[10,10])) :
    paddedScan X 0 1 (6+exitCarry X.reverse 1) 4=Y++[10] := by
  have hX : bounded X := fun x hx =>
    h.1 x (List.mem_append_left _ hx)
  have hc : exitCarry X 0≤1 := exit_bound X 0 (by decide) hX
  have hr : exitCarry X.reverse 1≤1 :=
    exit_bound X.reverse 1 (by decide)
      (fun x hx => hX x (List.mem_reverse.mp hx))
  have hcq : (14+exitCarry X 0)/10=1 := by omega
  have hcm : (14+exitCarry X 0)%10=4+exitCarry X 0 := by omega
  have hlo : digits (X++[14,14]) 0=digits X 0++[4+exitCarry X 0,5] := by
    simp [digits_append,digits,hcq,hcm]
  have hhi : (digits (X++[14,14]).reverse 1).reverse=
      (digits X.reverse 1).reverse++[5,5] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (X++[14,14]).reverse 1=exitCarry X.reverse 1 := by
    simp [List.reverse_append,exitCarry]
  have hl : (tableFrame 10).lowIn=0 := rfl
  have hH0 : (tableFrame 10).highLeft0=[6] := rfl
  have hH1 : (tableFrame 10).highLeft1=[7] := rfl
  have hR : (tableFrame 10).highRight0=[] := rfl
  have hTL : (tableFrame 10).targetLeft=[] := rfl
  have hTR : (tableFrame 10).targetRight.length=1 := rfl
  have hpad :
      (if exitCarry (X++[14,14]).reverse 1=0 then
        (tableFrame 10).highLeft0 else (tableFrame 10).highLeft1)=
      [6+exitCarry X.reverse 1] := by
    rw [hex]
    by_cases hz : exitCarry X.reverse 1=0
    · simp [hz,hH0]
    · have he : exitCarry X.reverse 1=1 := by omega
      simp [he,hH1]
  have hwnd : window (X++[14,14]) 0 1 [5]
      [6+exitCarry X.reverse 1] []=Y++[10,10,10] := by
    simpa only [frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,hpad,
      List.nil_append,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits X 0++[4+exitCarry X 0]).length=
      ((6+exitCarry X.reverse 1)::(digits X.reverse 1).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [5,5]) (l₂' := [5,5]) hlen
  have hraw : window (X++[14,14]) 0 1 [5]
      [6+exitCarry X.reverse 1] []=
      paddedScan X 0 1 (6+exitCarry X.reverse 1) 4++[10,10] := by
    unfold window
    rw [hlo,hhi]
    simpa only [PhaseFourteenThirtySmallOnePrefixInverse.paddedScan,
      List.append_assoc,List.cons_append,List.nil_append,List.append_nil,
      List.zipWith_cons_cons,List.zipWith_nil_left,Nat.reduceAdd] using hj
  have hcancel :
      paddedScan X 0 1 (6+exitCarry X.reverse 1) 4++[10,10]=
      (Y++[10])++[10,10] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append]
      using hraw.symm.trans hwnd
  exact List.append_cancel_right hcancel

theorem phase11_full_word_ports (X Y : List Nat)
    (h : Accept (leftFrame (tableFrame 11) 1 1 2)
      (X++[10,10]) (Y++[2,2])) :
    Y=N152CarrySeparation.NeutralRunInverse.aligned X 1 1 ∧
      exitCarry X 1=1 ∧ exitCarry X.reverse 1=1 := by
  have hX : bounded X := fun x hx =>
    h.1 x (List.mem_append_left _ hx)
  have hc : exitCarry X 1≤1 := exit_bound X 1 (by decide) hX
  have hr : exitCarry X.reverse 1≤1 :=
    exit_bound X.reverse 1 (by decide)
      (fun x hx => hX x (List.mem_reverse.mp hx))
  have hcq : (10+exitCarry X 1)/10=1 := by omega
  have hcm : (10+exitCarry X 1)%10=exitCarry X 1 := by omega
  have hmod : exitCarry X 1%10=exitCarry X 1 := Nat.mod_eq_of_lt (by omega)
  have hdiv : exitCarry X 1/10=0 := Nat.div_eq_of_lt (by omega)
  have hl : (tableFrame 11).lowIn=1 := rfl
  have hH0 : (tableFrame 11).highLeft0=[] := rfl
  have hH1 : (tableFrame 11).highLeft1=[] := rfl
  have hR : (tableFrame 11).highRight0.length=1 := rfl
  have hTL : (tableFrame 11).targetLeft=[] := rfl
  have hTR : (tableFrame 11).targetRight.length=1 := rfl
  have hp0 : (tableFrame 11).prefix0=false := rfl
  have hp1 : (tableFrame 11).prefix1=true := rfl
  have hex : exitCarry (X++[10,10]).reverse 1=exitCarry X.reverse 1 := by
    simp [List.reverse_append,exitCarry]
  have hwnd : window (X++[10,10]) 1 1 [1] [] [1]=Y++[2,2,2] := by
    simpa only [frameWindow,leftFrame,hl,hH0,hH1,hR,hTL,hTR,
      List.replicate_succ,List.replicate_zero,ite_self,List.nil_append,
      List.append_assoc,List.cons_append] using h.2.2.1
  have hraw : window (X++[10,10]) 1 1 [1] [] [1]=
      N152CarrySeparation.NeutralRunInverse.aligned X 1 1++
        [1+exitCarry X 1,2,2] := by
    rw [odd_window,aligned_append]
    simp [N152CarrySeparation.NeutralRunInverse.aligned,digits,exitCarry,
      hcq,hcm,hmod,hdiv,List.append_assoc,Nat.add_comm]
  have hcancel :
      (N152CarrySeparation.NeutralRunInverse.aligned X 1 1++
        [1+exitCarry X 1])++[2,2]=(Y++[2])++[2,2] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append]
      using hraw.symm.trans hwnd
  have hparts := List.append_cancel_right hcancel
  have hlast := congrArg (fun L : List Nat => L.getLastD 0) hparts
  simp only [List.getLastD_concat] at hlast
  have hcOne : exitCarry X 1=1 := by omega
  have halign : N152CarrySeparation.NeutralRunInverse.aligned X 1 1=Y := by
    have he : N152CarrySeparation.NeutralRunInverse.aligned X 1 1++[2]=Y++[2] := by
      simpa only [hcOne,Nat.reduceAdd] using hparts
    exact List.append_cancel_right he
  have hrOne : exitCarry X.reverse 1=1 := by
    have hg : (if exitCarry X.reverse 1=0 then false else true)=true := by
      simpa only [leftFrame,hp0,hp1,hex] using h.2.1
    have hn : exitCarry X.reverse 1≠0 := by
      intro hz
      simp [hz] at hg
    omega
  exact ⟨halign.symm,hcOne,hrOne⟩

theorem phase10_full_prefix_terminal16 (X Y : List Nat)
    (hX : bounded X)
    (hMap : paddedScan X 0 1 (6+exitCarry X.reverse 1) 4=Y++[10]) :
    Terminal16State (Y++[10,13]) 6 ∧
      Y++[10,13,16]=phase38Scan (X++[14,8]) 0
        (6+exitCarry X.reverse 1) ∧
      Y.length=X.length := by
  have hScan : Y++[10]=paddedScan X 0 1 (6+exitCarry X.reverse 1) 4 :=
    hMap.symm
  have hState := padded_terminal16_state X (Y++[10]) 0 1
    (6+exitCarry X.reverse 1) 4 6 hX (by decide) (by decide)
    (by decide) (by simp only [Nat.add_zero]) hScan
  have hEmbed := phase38_padded_two_tail_embedding X 0 1
    (6+exitCarry X.reverse 1) 4 hX (by decide) (by decide) (by decide)
  have hWhole : Y++[10,13,16]=phase38Scan (X++[14,8]) 0
      (6+exitCarry X.reverse 1) := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,←hScan,
      List.append_assoc,List.cons_append,List.nil_append] using hEmbed.symm
  have hLength := congrArg List.length hScan
  rw [padded_scan_length] at hLength
  simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add] at hLength
  refine ⟨?_,hWhole,Nat.add_right_cancel hLength⟩
  simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,
    List.nil_append] using hState

abbrev PhaseTenTwelveSameWordState
    (Q : Nat → List Nat) (B : List Nat) : Prop :=
  PhaseTwelveFourteenSameWordState Q B ∧
    bounded (Q 10) ∧ bounded (Q 11) ∧
    paddedScan (Q 10) 0 1 (6+exitCarry (Q 10).reverse 1) 4=Q 11++[10] ∧
    exitCarry (Q 11) 1=1 ∧ exitCarry (Q 11).reverse 1=1 ∧
    Q 12=N152CarrySeparation.NeutralRunInverse.aligned (Q 11) 1 1 ∧
    Terminal16State (Q 11++[10,13]) 6 ∧
    Q 11++[10,13,16]=phase38Scan (Q 10++[14,8]) 0
      (6+exitCarry (Q 10).reverse 1) ∧
    (Q 11).length=(Q 10).length ∧
    (Q 12).length=(Q 11).length

theorem phase12_state_phase10_phase11_same_word
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (B : List Nat)
    (hState : PhaseTwelveFourteenSameWordState Q B) :
    PhaseTenTwelveSameWordState Q B := by
  have h10 := h 10 (by decide)
  change Accept (leftFrame (tableFrame 10) 1 5 10)
    (Q 10++[14,14]) (Q 11++[10,10]) at h10
  have h11 := h 11 (by decide)
  change Accept (leftFrame (tableFrame 11) 1 1 2)
    (Q 11++[10,10]) (Q 12++[2,2]) at h11
  have hX : bounded (Q 10) := fun x hx =>
    h10.1 x (List.mem_append_left _ hx)
  have hY : bounded (Q 11) := fun x hx =>
    h11.1 x (List.mem_append_left _ hx)
  have hMap := phase10_full_prefix (Q 10) (Q 11) h10
  obtain ⟨hRow12,hForward,hReverse⟩ := phase11_full_word_ports (Q 11) (Q 12) h11
  obtain ⟨hTerminal,hWhole,hLength10⟩ :=
    phase10_full_prefix_terminal16 (Q 10) (Q 11) hX hMap
  have hLength11 : (Q 12).length=(Q 11).length := by
    rw [hRow12,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length]
  exact ⟨hState,hX,hY,hMap,hForward,hReverse,hRow12,
    hTerminal,hWhole,hLength10,hLength11⟩

theorem returning_phase10_phase12_same_word
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    ∃ B, PhaseTenTwelveSameWordState Q B := by
  obtain ⟨B,hState⟩ := returning_phase12_phase14_same_word Q h
  exact ⟨B,phase12_state_phase10_phase11_same_word Q h B hState⟩

#print axioms phase10_full_prefix
#print axioms phase11_full_word_ports
#print axioms phase10_full_prefix_terminal16
#print axioms phase12_state_phase10_phase11_same_word
#print axioms returning_phase10_phase12_same_word
end PhaseTenTwelveSameWordTerminalState
end UniformCapLeftTailDynamics
