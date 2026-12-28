import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenThirtySmallOnePrefixTables

/-! Necessary same-word prefixes for the late fifth10/sixth14 branch.
The phase38 seed is only [6,6,8,12]. Both inverse calls retain the full
terminal equations and actual reflected inlets; the source suffix is arbitrary.
The two phase37 sixth16 alternatives are rejected by the same phase36 word. -/
namespace UniformCapLeftTailDynamics.PhaseThirtySixThirtyEightTenFourteenPrefixes
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseFourteenThirtySmallOnePrefixTables
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def tenFourteenPhase38Config : PrefixConfig :=
  ⟨0,1,0,7,false,[[6,6,8,12]],[0,1],[]⟩

def tenFourteenPhase36Config : PrefixConfig :=
  ⟨0,0,0,3,false,[[7,5,2,11,18]],[0,1],[]⟩

abbrev TenFourteenRawPrefixRows (b : Nat) (P : List Nat) : Prop :=
  (b=8 ∧
    (P=[6,6,8,12,12,8,9] ∨ P=[6,6,8,12,12,8,14] ∨
     P=[6,6,8,12,16,18,14])) ∨
  (b=9 ∧
    (P=[6,6,8,12,12,4,0] ∨ P=[6,6,8,12,12,8,9] ∨
     P=[6,6,8,12,12,8,10] ∨ P=[6,6,8,12,12,8,14] ∨
     P=[6,6,8,12,16,18,9] ∨ P=[6,6,8,12,16,18,14]))

abbrev TenFourteenPrefixRows (b : Nat) (P : List Nat) : Prop :=
  (b=8 ∧
    (P=[6,6,8,12,12,8,9] ∨ P=[6,6,8,12,12,8,14])) ∨
  (b=9 ∧
    (P=[6,6,8,12,12,4,0] ∨ P=[6,6,8,12,12,8,9] ∨
     P=[6,6,8,12,12,8,10] ∨ P=[6,6,8,12,12,8,14]))

private theorem phase38_correlated_certificate :
    ([4,5,6,7,8,9] : List Nat).all (fun b =>
      (runPrefix tenFourteenPhase38Config [11,6,11,13,10,14,b]).all
        (fun P => decide (TenFourteenRawPrefixRows b P)))=true := by
  decide

private theorem phase36_sixteen_empty_certificate :
    ([[8,6,6,8,12,16,18,9],[8,6,6,8,12,16,18,14]] : List (List Nat)).all
      (fun P => decide (runPrefix tenFourteenPhase36Config P=[]))=true := by
  decide

private theorem bit_mem (r : Nat) (hr : r≤1) :
    r∈([0,1] : List Nat) := by
  have hc : r=0 ∨ r=1 := by omega
  rcases hc with rfl|rfl <;> decide

/-- The two maps use the same T and V. The lower length bound is supplied
by the actual word, rather than a fixed width assumption. -/
theorem complete_phase36_phase38_fourteen_prefix_rows
    (T V Z : List Nat) (b : Nat)
    (hT : bounded T) (hV : bounded V)
    (hR : bounded (N152CarrySeparation.NeutralRunInverse.aligned T 0 0))
    (hU : bounded (N152CarrySeparation.NeutralRunInverse.aligned V 0 1))
    (hTlen : 7≤T.length)
    (hTseed : ∃ A, T=[6,6,8,12]++A)
    (hVseed : ∃ A, V=[7,5,2,11,18]++A)
    (hTr : exitCarry T.reverse 0=0)
    (hVr : exitCarry V.reverse 1=0)
    (hblo : 4≤b) (hbhi : b≤9)
    (h38 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned T 0 0) 1 0
      (7+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned T 0 0).reverse 0) 8
        =[11,6,11,13,10,14,b]++Z)
    (h36 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned V 0 1) 0 0
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned V 0 1).reverse 0) 2
        =(8::T)++[4]) :
    TenFourteenPrefixRows b (T.take 7) := by
  have hbmem : b∈([4,5,6,7,8,9] : List Nat) := by
    have hc : b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 := by omega
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hRport :
      exitCarry (N152CarrySeparation.NeutralRunInverse.aligned T 0 0).reverse 0
        ∈([0,1] : List Nat) :=
    bit_mem _ (exit_bound _ 0 (by decide)
      (fun x hx => hR x (List.mem_reverse.mp hx)))
  have hcover38 : T.take 7∈
      runPrefix tenFourteenPhase38Config [11,6,11,13,10,14,b] :=
    run_prefix_cover tenFourteenPhase38Config T [6,6,8,12]
      [11,6,11,13,10,14,b] Z 0 0 8 hT hR
      (by decide) (by decide) (by decide) (by decide)
      hTlen hTseed (by decide) hTr hRport h38
  have hraw : TenFourteenRawPrefixRows b (T.take 7) :=
    of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp phase38_correlated_certificate b hbmem)
      (T.take 7) hcover38)
  have hVlen : 8≤V.length := by
    have hn := congrArg List.length h36
    rw [padded_scan_length,aligned_length] at hn
    simp only [List.length_append,List.length_cons,List.length_nil] at hn
    omega
  have hcut36 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned V 0 1) 0 0
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned V 0 1).reverse 0) 2
        =(8::T.take 7)++(T.drop 7++[4]) := by
    calc
      _=(8::T)++[4] := h36
      _=(8::(T.take 7++T.drop 7))++[4] :=
        congrArg (fun A : List Nat => (8::A)++[4])
          (List.take_append_drop 7 T).symm
      _=(8::T.take 7)++(T.drop 7++[4]) := by
        simp only [List.cons_append,List.append_assoc]
  have hUport :
      exitCarry (N152CarrySeparation.NeutralRunInverse.aligned V 0 1).reverse 0
        ∈([0,1] : List Nat) :=
    bit_mem _ (exit_bound _ 0 (by decide)
      (fun x hx => hU x (List.mem_reverse.mp hx)))
  have hcover36 : V.take 8∈runPrefix tenFourteenPhase36Config (8::T.take 7) := by
    have hlen : (tenFourteenPhase36Config.prepend++(8::T.take 7)).length≤V.length := by
      simpa only [tenFourteenPhase36Config,List.nil_append,List.length_cons,
        List.length_take_of_le hTlen,Nat.reduceAdd] using hVlen
    have hc := run_prefix_cover tenFourteenPhase36Config V [7,5,2,11,18]
      (8::T.take 7) (T.drop 7++[4]) 1 0 2 hV hU
      (by decide) (by decide) (by decide) (by decide)
      hlen hVseed (by decide) hVr hUport hcut36
    simpa only [tenFourteenPhase36Config,List.nil_append,List.length_cons,
      List.length_take_of_le hTlen,Nat.reduceAdd] using hc
  have hno16 : ¬ (T.take 7=[6,6,8,12,16,18,9] ∨
      T.take 7=[6,6,8,12,16,18,14]) := by
    intro hbad
    have hmem : 8::T.take 7∈
        ([[8,6,6,8,12,16,18,9],[8,6,6,8,12,16,18,14]] : List (List Nat)) := by
      rcases hbad with h9|h14
      · rw [h9]; decide
      · rw [h14]; decide
    have hempty : runPrefix tenFourteenPhase36Config (8::T.take 7)=[] :=
      of_decide_eq_true (List.all_eq_true.mp
        phase36_sixteen_empty_certificate (8::T.take 7) hmem)
    have hnil : V.take 8∈([] : List (List Nat)) := by
      simpa only [hempty] using hcover36
    exact List.not_mem_nil hnil
  rcases hraw with ⟨hb,hP⟩|⟨hb,hP⟩
  · refine Or.inl ⟨hb,?_⟩
    rcases hP with h9|h14|hbad
    · exact Or.inl h9
    · exact Or.inr h14
    · exact False.elim (hno16 (Or.inr hbad))
  · refine Or.inr ⟨hb,?_⟩
    rcases hP with h0|h9|h10|h14|hbad9|hbad14
    · exact Or.inl h0
    · exact Or.inr (Or.inl h9)
    · exact Or.inr (Or.inr (Or.inl h10))
    · exact Or.inr (Or.inr (Or.inr h14))
    · exact False.elim (hno16 (Or.inl hbad9))
    · exact False.elim (hno16 (Or.inr hbad14))

#print axioms UniformCapLeftTailDynamics.PhaseThirtySixThirtyEightTenFourteenPrefixes.complete_phase36_phase38_fourteen_prefix_rows
end UniformCapLeftTailDynamics.PhaseThirtySixThirtyEightTenFourteenPrefixes
