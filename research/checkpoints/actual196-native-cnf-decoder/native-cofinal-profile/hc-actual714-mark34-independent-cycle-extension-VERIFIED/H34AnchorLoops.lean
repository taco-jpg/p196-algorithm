import Actual714ObserverControl
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000

/-- Actual product memory of both marking observers. -/
def h34Group : DFA 4 := join h3Group h4Group

theorem h34_run (xs : List Nat) :
    h34Group.run h34Group.start xs=pack (h3Group.run h3Group.start xs) (h4Group.run h4Group.start xs) := by
  unfold h34Group
  rw [join_start,join_run]

def h34N4 : MixedNode HCStates HCStates := (6,274972,308852)
def h34N1 : MixedNode HCStates HCStates := (3,304404,308852)
def h34N2 : MixedNode HCStates HCStates := (4,300200,308852)

theorem h34ArcS3b : MixedArc hcProfile hcProfile h3iNode13 h3iNode12 0 3 := by decide +kernel
theorem h34ArcS4a : MixedArc hcProfile hcProfile h3iNode12 h34N4 4 4 := by decide +kernel
theorem h34ArcS4b : MixedArc hcProfile hcProfile h34N4 h3iNode12 0 4 := by decide +kernel
theorem h34ArcT3a : MixedArc hcProfile hcProfile h3iNode12 h34N1 1 1 := by decide +kernel
theorem h34ArcT3b : MixedArc hcProfile hcProfile h34N1 h34N2 2 3 := by decide +kernel
theorem h34ArcT3c : MixedArc hcProfile hcProfile h34N2 h3iNode12 0 2 := by decide +kernel
theorem h34ArcT4a : MixedArc hcProfile hcProfile h3iNode12 h34N2 2 2 := by decide +kernel
theorem h34ArcT4b : MixedArc hcProfile hcProfile h34N2 h34N2 2 4 := by decide +kernel

/-- Four exact concatenable cycles at the SAME original paired carry
    and observer node. Their mod2 mark vectors are independent. -/
theorem h34CycleS3 (xs ys : List Nat)
    (h : MixedTrace hcProfile hcProfile h3iNode12 xs ys) :
    MixedTrace hcProfile hcProfile h3iNode12 (xs++[3,0]) (ys++[3,3]) := by
  simpa only [List.append_assoc] using
    mixed_trace_more hcProfile hcProfile (mixed_trace_more hcProfile hcProfile h h3iArc15) h34ArcS3b

theorem h34CycleS4 (xs ys : List Nat)
    (h : MixedTrace hcProfile hcProfile h3iNode12 xs ys) :
    MixedTrace hcProfile hcProfile h3iNode12 (xs++[4,0]) (ys++[4,4]) := by
  simpa only [List.append_assoc] using
    mixed_trace_more hcProfile hcProfile (mixed_trace_more hcProfile hcProfile h h34ArcS4a) h34ArcS4b

theorem h34CycleT3 (xs ys : List Nat)
    (h : MixedTrace hcProfile hcProfile h3iNode12 xs ys) :
    MixedTrace hcProfile hcProfile h3iNode12 (xs++[1,2,0]) (ys++[1,3,2]) := by
  have h1 := mixed_trace_more hcProfile hcProfile h h34ArcT3a
  have h2 := mixed_trace_more hcProfile hcProfile h1 h34ArcT3b
  simpa only [List.append_assoc] using mixed_trace_more hcProfile hcProfile h2 h34ArcT3c

theorem h34CycleT4 (xs ys : List Nat)
    (h : MixedTrace hcProfile hcProfile h3iNode12 xs ys) :
    MixedTrace hcProfile hcProfile h3iNode12 (xs++[2,2,0]) (ys++[2,4,2]) := by
  have h1 := mixed_trace_more hcProfile hcProfile h h34ArcT4a
  have h2 := mixed_trace_more hcProfile hcProfile h1 h34ArcT4b
  simpa only [List.append_assoc] using mixed_trace_more hcProfile hcProfile h2 h34ArcT3c

def h34Opt (b : Bool) (L : List Nat) : List Nat := if b then L else []

theorem h34_optional_cycle (u v : List Nat)
    (he : ∀ xs ys, MixedTrace hcProfile hcProfile h3iNode12 xs ys →
      MixedTrace hcProfile hcProfile h3iNode12 (xs++u) (ys++v))
    (b : Bool) {xs ys : List Nat}
    (h : MixedTrace hcProfile hcProfile h3iNode12 xs ys) :
    MixedTrace hcProfile hcProfile h3iNode12 (xs++h34Opt b u) (ys++h34Opt b v) := by
  cases b
  · simpa only [h34Opt,Bool.false_eq_true,if_false,List.append_nil] using h
  · simpa only [h34Opt,if_true] using he xs ys h

def h34PredInPrefix (a b c d : Bool) : List Nat :=
  [10,18,0,0]++h34Opt a [3,0]++h34Opt b [4,0]++h34Opt c [1,2,0]++h34Opt d [2,2,0]

def h34PredOutPrefix (a b c d : Bool) : List Nat :=
  [1,10,9,0]++h34Opt a [3,3]++h34Opt b [4,4]++h34Opt c [1,3,2]++h34Opt d [2,4,2]

def h34PredIn (a b c d : Bool) (n : Nat) : List Nat :=
  (h34PredInPrefix a b c d++List.replicate n 0)++[3]

def h34PredOut (a b c d : Bool) (n : Nat) : List Nat :=
  (h34PredOutPrefix a b c d++List.replicate n 0)++[3]

def h34U (a b c d : Bool) (n : Nat) : Word := ⟨h34PredIn a b c d n,slotCenter 0⟩
def h34V (a b c d : Bool) (n : Nat) : Word := ⟨h34PredOut a b c d n,slotCenter 4⟩

theorem h34PredTrace (a b c d : Bool) (n : Nat) :
    MixedTrace hcProfile hcProfile h3iNode13 (h34PredIn a b c d n) (h34PredOut a b c d n) := by
  have t0 := mixed_trace_start hcProfile hcProfile
  have t1 := mixed_trace_more hcProfile hcProfile t0 h3iArc10
  have t2 := mixed_trace_more hcProfile hcProfile t1 h3iArc11
  have t3 := mixed_trace_more hcProfile hcProfile t2 h3iArc12
  have t4 := mixed_trace_more hcProfile hcProfile t3 h3iArc13
  have t5 := h34_optional_cycle _ _ h34CycleS3 a t4
  have t6 := h34_optional_cycle _ _ h34CycleS4 b t5
  have t7 := h34_optional_cycle _ _ h34CycleT3 c t6
  have t8 := h34_optional_cycle _ _ h34CycleT4 d t7
  have t9 := h3r_repeat_unit t8 h3iArc14 n
  have t10 := mixed_trace_more hcProfile hcProfile t9 h3iArc15
  simpa only [h34PredIn,h34PredOut,h34PredInPrefix,h34PredOutPrefix,List.append_assoc,List.append_nil] using t10

theorem h34PredFamily (a b c d : Bool) : H3RFamily (h34U a b c d) (h34V a b c d) h3iPred h3iAlt := by
  intro n
  obtain ⟨hl,hx,hy⟩ := h3r_finish (h34PredTrace a b c d n) (0 : Fin 11) h3iRow h3i_finAltOne
  refine ⟨?_,hx,rfl,?_,rfl⟩
  · simpa only [h34U,h34V,h3iRow,Option.toList,List.append_nil] using hl
  · simpa only [h34V,h3iRow,Option.toList,List.append_nil,DFA.run_nil] using hy

theorem h34_step_zero (s : Fin 4) : h34Group.step s 0=s := by
  revert s
  decide +kernel

theorem h34_replicate_zero (s : Fin 4) (n : Nat) :
    h34Group.run s (List.replicate n 0)=s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,DFA.run_cons,h34_step_zero,ih]

theorem h34_zero_insert (xs ys : List Nat) (n : Nat) :
    h34Group.run h34Group.start ((xs++List.replicate n 0)++ys)=
      h34Group.run h34Group.start (xs++ys) := by
  rw [DFA.run_append,DFA.run_append,h34_replicate_zero,DFA.run_append]

def h34Bits (a b : Bool) : Fin 4 :=
  pack (if a then (0 : Fin 2) else 1) (if b then (1 : Fin 2) else 0)

theorem h34Bits_cover (g : Fin 4) : ∃ a b : Bool, h34Bits a b=g := by
  revert g
  decide +kernel

theorem h34PredStates (a b c d : Bool) (n : Nat) :
    h34Group.run h34Group.start (h34U a b c d n).pairs=h34Bits a b ∧
    h34Group.run h34Group.start (h34V a b c d n).pairs=h34Bits c d := by
  change h34Group.run h34Group.start ((h34PredInPrefix a b c d++List.replicate n 0)++[3])=h34Bits a b ∧
    h34Group.run h34Group.start ((h34PredOutPrefix a b c d++List.replicate n 0)++[3])=h34Bits c d
  rw [h34_zero_insert,h34_zero_insert]
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

theorem h34PredLen (a b c d : Bool) (n : Nat) :
    (h34U a b c d n).pairs.length=(h34PredInPrefix a b c d).length+1+n := by
  simp only [h34U,h34PredIn,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  omega

theorem h34PredEdge (a b c d : Bool) (r : Fin 2) :
    ∀ B, ActionTailEdge h34Group B (h3iPred,r,h34Bits a b)
      (h3iAlt,cellParity r h3iPred.2 h3iAlt.2,h34Bits c d) := by
  apply cofinal_family_signature_edge h34Group _ _ _ _ (h34PredFamily a b c d) ?_ r _ _
  · intro B
    obtain ⟨n,hn,hr⟩ := parikh_shift_residue 2 ((h34PredInPrefix a b c d).length+1) r.val B
      (by decide) r.isLt
    refine ⟨n,hn,?_⟩
    change (parityOf (h34U a b c d n).pairs.length,h34Group.run h34Group.start (h34U a b c d n).pairs,
      h34Group.run h34Group.start (h34V a b c d n).pairs) =
        (r,h34Bits a b,h34Bits c d)
    rw [(h34PredStates a b c d n).1,(h34PredStates a b c d n).2]
    have he : parityOf (h34U a b c d n).pairs.length=r := by
      apply Fin.ext
      change (h34U a b c d n).pairs.length%2=r.val
      rwa [h34PredLen]
    rw [he]
  · intro n
    rw [h34PredLen]
    omega

/-- Every one of the 16 source and target group-signature pairs is
    cofinally physically realized at fixed selected cells, for BOTH
    actual source parities. No claim of coverage outside this anchor. -/
theorem h34Pred_all_states (r : Fin 2) (g g' : Fin 4) :
    ∀ B, ActionTailEdge h34Group B (h3iPred,r,g)
      (h3iAlt,cellParity r h3iPred.2 h3iAlt.2,g') := by
  obtain ⟨a,b,ha⟩ := h34Bits_cover g
  obtain ⟨c,d,hb⟩ := h34Bits_cover g'
  rw [←ha,←hb]
  exact h34PredEdge a b c d r

#print axioms h34Group
#print axioms h34_run
#print axioms h34N4
#print axioms h34N1
#print axioms h34N2
#print axioms h34ArcS3b
#print axioms h34ArcS4a
#print axioms h34ArcS4b
#print axioms h34ArcT3a
#print axioms h34ArcT3b
#print axioms h34ArcT3c
#print axioms h34ArcT4a
#print axioms h34ArcT4b
#print axioms h34CycleS3
#print axioms h34CycleS4
#print axioms h34CycleT3
#print axioms h34CycleT4
#print axioms h34Opt
#print axioms h34_optional_cycle
#print axioms h34PredInPrefix
#print axioms h34PredOutPrefix
#print axioms h34PredIn
#print axioms h34PredOut
#print axioms h34U
#print axioms h34V
#print axioms h34PredTrace
#print axioms h34PredFamily
#print axioms h34_step_zero
#print axioms h34_replicate_zero
#print axioms h34_zero_insert
#print axioms h34Bits
#print axioms h34Bits_cover
#print axioms h34PredStates
#print axioms h34PredLen
#print axioms h34PredEdge
#print axioms h34Pred_all_states
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
