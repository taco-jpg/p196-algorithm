import OriginalLinkMod9Coset
import PairedCycleActionSubgroup
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000
variable {K : Nat}

/-- Joint two-mark and weighted-digit residue finite observer. -/
def h349Group : DFA 36 := join h34Group weighted9Group

theorem h349_run (xs : List Nat) :
    h349Group.run h349Group.start xs=
      pack (h34Group.run h34Group.start xs) (weighted9Group.run weighted9Group.start xs) := by
  unfold h349Group
  rw [join_start,join_run]

theorem cycleRepeat_sum_exact (xs : List Nat) (n : Nat) :
    (cycleRepeat xs n).sum=n*xs.sum := by
  induction n with
  | zero => simp [cycleRepeat]
  | succ n ih => rw [cycleRepeat,pair_sum_append,ih,Nat.succ_mul]

theorem cycleRepeat_length_exact (xs : List Nat) (n : Nat) :
    (cycleRepeat xs n).length=n*xs.length := by
  induction n with
  | zero => simp [cycleRepeat]
  | succ n ih => rw [cycleRepeat,List.length_append,ih,Nat.succ_mul]

theorem zeroReplicate_sum (n : Nat) : (List.replicate n (0 : Nat)).sum=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ,List.sum_cons,ih,Nat.zero_add]

theorem cycleRepeat_run_fixed (G : DFA K) (xs : List Nat)
    (h : ∀ s, G.run s xs=s) (n : Nat) (s : Fin K) :
    G.run s (cycleRepeat xs n)=s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cycleRepeat,DFA.run_append,ih,h]

/-- Double the source4 cycle to preserve BOTH mark bits. Its source
    digit sum increases by 8, output by 16. -/
theorem h349_double_segment :
    ExactPairedSegment hcProfile hcProfile h3iNode12 h3iNode12
      [4,0,4,0] [4,4,4,4] := by
  have h1 : ExactPairedSegment hcProfile hcProfile h3iNode12 h3iNode12 [4,0] [4,4] := by
    exact ExactPairedSegment.snoc (ExactPairedSegment.snoc (ExactPairedSegment.nil _) h34ArcS4a) h34ArcS4b
  exact exact_segment_append hcProfile hcProfile h1 h1

theorem h349_double_in_mark_fixed (s : Fin 4) : h34Group.run s [4,0,4,0]=s := by
  revert s
  decide +kernel
theorem h349_double_out_mark_fixed (s : Fin 4) : h34Group.run s [4,4,4,4]=s := by
  revert s
  decide +kernel

/-- Every source residue is reachable by multiples of the exact +8
    shift modulo9. This uses actual invertibility, not independent target
    residue selection. -/
theorem add8_residue_any (x : Nat) (s : Fin 9) :
    ∃ m : Nat, (x+8*m)%9=s.val := by
  let m := (x%9+9-s.val)%9
  refine ⟨m,?_⟩
  dsimp [m]
  have hs := s.isLt
  omega

def h349PredInPrefix (a b : Bool) (m : Nat) : List Nat :=
  h34PredInPrefix a b true false++cycleRepeat [4,0,4,0] m
def h349PredOutPrefix (a b : Bool) (m : Nat) : List Nat :=
  h34PredOutPrefix a b true false++cycleRepeat [4,4,4,4] m
def h349PredIn (a b : Bool) (m n : Nat) : List Nat :=
  (h349PredInPrefix a b m++List.replicate n 0)++[3]
def h349PredOut (a b : Bool) (m n : Nat) : List Nat :=
  (h349PredOutPrefix a b m++List.replicate n 0)++[3]
def h349U (a b : Bool) (m n : Nat) : Word := ⟨h349PredIn a b m n,slotCenter 0⟩
def h349V (a b : Bool) (m n : Nat) : Word := ⟨h349PredOut a b m n,slotCenter 4⟩

theorem h349PredTrace (a b : Bool) (m n : Nat) :
    MixedTrace hcProfile hcProfile h3iNode13 (h349PredIn a b m n) (h349PredOut a b m n) := by
  have t0 := mixed_trace_start hcProfile hcProfile
  have t1 := mixed_trace_more hcProfile hcProfile t0 h3iArc10
  have t2 := mixed_trace_more hcProfile hcProfile t1 h3iArc11
  have t3 := mixed_trace_more hcProfile hcProfile t2 h3iArc12
  have t4 := mixed_trace_more hcProfile hcProfile t3 h3iArc13
  have t5 := h34_optional_cycle _ _ h34CycleS3 a t4
  have t6 := h34_optional_cycle _ _ h34CycleS4 b t5
  have t7 := h34_optional_cycle _ _ h34CycleT3 true t6
  have t8 := h34_optional_cycle _ _ h34CycleT4 false t7
  have t9 := exact_segment_extend hcProfile hcProfile
    (cycleRepeat_segment hcProfile hcProfile h349_double_segment m) t8
  have t10 := h3r_repeat_unit t9 h3iArc14 n
  have t11 := mixed_trace_more hcProfile hcProfile t10 h3iArc15
  simpa only [h349PredIn,h349PredOut,h349PredInPrefix,h349PredOutPrefix,
    h34PredInPrefix,h34PredOutPrefix,List.append_assoc,List.append_nil] using t11

theorem h349PredFamily (a b : Bool) (m : Nat) : H3RFamily (h349U a b m) (h349V a b m) h3iPred h3iAlt := by
  intro n
  obtain ⟨hl,hx,hy⟩ := h3r_finish (h349PredTrace a b m n) (0 : Fin 11) h3iRow h3i_finAltOne
  refine ⟨?_,hx,rfl,?_,rfl⟩
  · simpa only [h349U,h349V,h3iRow,Option.toList,List.append_nil] using hl
  · simpa only [h349V,h3iRow,Option.toList,List.append_nil,DFA.run_nil] using hy

theorem h349PredMarkStates (a b : Bool) (m n : Nat) :
    h34Group.run h34Group.start (h349U a b m n).pairs=h34Bits a b ∧
    h34Group.run h34Group.start (h349V a b m n).pairs=0 := by
  constructor
  · change h34Group.run h34Group.start (((h34PredInPrefix a b true false++cycleRepeat [4,0,4,0] m)++
      List.replicate n 0)++[3])=h34Bits a b
    rw [h34_zero_insert,DFA.run_append,DFA.run_append,cycleRepeat_run_fixed _ _ h349_double_in_mark_fixed]
    simpa only [h34U,h34PredIn,List.replicate_zero,List.append_nil,DFA.run_append] using
      (h34PredStates a b true false 0).1
  · change h34Group.run h34Group.start (((h34PredOutPrefix a b true false++cycleRepeat [4,4,4,4] m)++
      List.replicate n 0)++[3])=0
    rw [h34_zero_insert,DFA.run_append,DFA.run_append,cycleRepeat_run_fixed _ _ h349_double_out_mark_fixed]
    simpa only [h34V,h34PredOut,List.replicate_zero,List.append_nil,DFA.run_append] using
      (h34PredStates a b true false 0).2

theorem h349PredSum (a b : Bool) (m n : Nat) :
    (h349U a b m n).pairs.sum=(h34PredInPrefix a b true false).sum+3+8*m := by
  simp only [h349U,h349PredIn,h349PredInPrefix,pair_sum_append,cycleRepeat_sum_exact,
    zeroReplicate_sum,List.sum_cons,List.sum_nil,Nat.add_zero]
  omega

theorem h349PredLen (a b : Bool) (m n : Nat) :
    (h349U a b m n).pairs.length=(h349PredInPrefix a b m).length+1+n := by
  simp only [h349U,h349PredIn,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  omega

/-- Fixed-center affine coset dictates target residue. -/
def predAltResidue (s : Fin 9) : Fin 9 :=
  ⟨(2*s.val+6)%9,Nat.mod_lt _ (by decide)⟩

theorem pred_alt_residue_exact {u v : Word} (hl : Link u v)
    (hu : u.center=slotCenter 0) (hv : v.center=slotCenter 4)
    (s : Fin 9) (hs : weighted9Group.run weighted9Group.start u.pairs=s) :
    weighted9Group.run weighted9Group.start v.pairs=predAltResidue s := by
  have h := original_link_mod9_center hl
  rw [hu,hv] at h
  have h0 : foldedCenterHalf (slotCenter 0)=0 := by decide
  have h4 : foldedCenterHalf (slotCenter 4)=3 := by decide
  rw [h0,h4,Nat.add_zero] at h
  have hu' := weighted9_run weighted9Group.start u.pairs
  rw [hs] at hu'
  change s.val=(0+u.pairs.sum)%9 at hu'
  apply Fin.ext
  rw [weighted9_run]
  change (0+v.pairs.sum)%9=(2*s.val+6)%9
  omega

/-- Any prescribed source pair of marked state and weighted9 residue;
    target mark00 is chosen, and target residue is forced, not arbitrary.
    Original exact cofinal links for either physical source parity. -/
theorem h349PredEdge (a b : Bool) (s : Fin 9) (r : Fin 2) :
    ∀ B, ActionTailEdge h349Group B (h3iPred,r,pack (h34Bits a b) s)
      (h3iAlt,cellParity r h3iPred.2 h3iAlt.2,pack (0 : Fin 4) (predAltResidue s)) := by
  obtain ⟨m,hm⟩ := add8_residue_any ((h34PredInPrefix a b true false).sum+3) s
  have hs : ∀ n, weighted9Group.run weighted9Group.start (h349U a b m n).pairs=s := by
    intro n
    apply Fin.ext
    rw [weighted9_run,h349PredSum]
    change (0+((h34PredInPrefix a b true false).sum+3+8*m))%9=s.val
    simpa only [Nat.zero_add] using hm
  have ht : ∀ n, weighted9Group.run weighted9Group.start (h349V a b m n).pairs=predAltResidue s :=
    fun n => pred_alt_residue_exact (h349PredFamily a b m n).1
      (h349PredFamily a b m n).2.2.1 (h349PredFamily a b m n).2.2.2.2 s (hs n)
  have hlen : ∀ n, n≤(h349U a b m n).pairs.length := by
    intro n
    rw [h349PredLen]
    omega
  apply cofinal_family_signature_edge h349Group _ _ _ _ (h349PredFamily a b m) hlen r _ _
  intro B
  obtain ⟨n,hn,hr⟩ := parikh_shift_residue 2 ((h349PredInPrefix a b m).length+1) r.val B
    (by decide) r.isLt
  refine ⟨n,hn,?_⟩
  change (parityOf (h349U a b m n).pairs.length,h349Group.run h349Group.start (h349U a b m n).pairs,
    h349Group.run h349Group.start (h349V a b m n).pairs) =
      (r,pack (h34Bits a b) s,pack (0 : Fin 4) (predAltResidue s))
  rw [h349_run,h349_run,(h349PredMarkStates a b m n).1,(h349PredMarkStates a b m n).2,hs n,ht n]
  have he : parityOf (h349U a b m n).pairs.length=r := by
    apply Fin.ext
    change (h349U a b m n).pairs.length%2=r.val
    rwa [h349PredLen]
  rw [he]

/-- All 36 source observer states, target chosen mark00 and unique
    physically forced residue. No independent target residue claim. -/
theorem h349Pred_all_source_states (r : Fin 2) (g : Fin 36) :
    ∀ B, ActionTailEdge h349Group B (h3iPred,r,g)
      (h3iAlt,cellParity r h3iPred.2 h3iAlt.2,
        pack (0 : Fin 4) (predAltResidue (unpack (N := 4) weighted9Group.positive g).2)) := by
  let sg := unpack (N := 4) weighted9Group.positive g
  obtain ⟨a,b,hab⟩ := h34Bits_cover sg.1
  have hg : pack sg.1 sg.2=g := by
    apply Fin.ext
    change g.val/9*9+g.val%9=g.val
    have h := Nat.mod_add_div g.val 9
    omega
  have he := h349PredEdge a b sg.2 r
  rw [hab,hg] at he
  exact he

#print axioms h349Group
#print axioms h349_run
#print axioms cycleRepeat_sum_exact
#print axioms cycleRepeat_length_exact
#print axioms zeroReplicate_sum
#print axioms cycleRepeat_run_fixed
#print axioms h349_double_segment
#print axioms h349_double_in_mark_fixed
#print axioms h349_double_out_mark_fixed
#print axioms add8_residue_any
#print axioms h349PredInPrefix
#print axioms h349PredOutPrefix
#print axioms h349PredIn
#print axioms h349PredOut
#print axioms h349U
#print axioms h349V
#print axioms h349PredTrace
#print axioms h349PredFamily
#print axioms h349PredMarkStates
#print axioms h349PredSum
#print axioms h349PredLen
#print axioms predAltResidue
#print axioms pred_alt_residue_exact
#print axioms h349PredEdge
#print axioms h349Pred_all_source_states
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
