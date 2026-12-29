import H349Actual714Cutoff
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000

/-- Arbitrary positive weighted digit-sum modulus, not a fixed size. -/
def weightedModGroup (m : Nat) (hm : 0<m) : DFA m where
  positive := hm
  step s q := ⟨(s.val+q)%m,Nat.mod_lt _ hm⟩
  final _ _ := false

theorem weightedMod_run (m : Nat) (hm : 0<m) (s : Fin m) (xs : List Nat) :
    ((weightedModGroup m hm).run s xs).val=(s.val+xs.sum)%m := by
  induction xs generalizing s with
  | nil =>
    simp only [DFA.run_nil,List.sum_nil,Nat.add_zero]
    exact (Nat.mod_eq_of_lt s.isLt).symm
  | cons q xs ih =>
    rw [DFA.run_cons,ih]
    change (((s.val+q)%m)+xs.sum)%m=(s.val+(q+xs.sum))%m
    rw [Nat.mod_add_mod,Nat.add_assoc]

theorem weightedMod_start_run (m : Nat) (hm : 0<m) (xs : List Nat) :
    ((weightedModGroup m hm).run (weightedModGroup m hm).start xs).val=xs.sum%m := by
  rw [weightedMod_run]
  change (0+xs.sum)%m=xs.sum%m
  rw [Nat.zero_add]

def h34MGroup (m : Nat) (hm : 0<m) : DFA (4*m) := join h34Group (weightedModGroup m hm)

theorem h34M_run (m : Nat) (hm : 0<m) (xs : List Nat) :
    (h34MGroup m hm).run (h34MGroup m hm).start xs=
      pack (h34Group.run h34Group.start xs) ((weightedModGroup m hm).run (weightedModGroup m hm).start xs) := by
  unfold h34MGroup
  rw [join_start,join_run]

/-- New literal neutral return cycle, sum+1/+2, no mark3 or4 on
    either side, returning to the exact existing joint row/HC anchor. -/
theorem hMArcNeutralBack : MixedArc hcProfile hcProfile h34N1 h3iNode12 0 1 := by decide +kernel
theorem hMNeutralSegment :
    ExactPairedSegment hcProfile hcProfile h3iNode12 h3iNode12 [1,0] [1,1] :=
  ExactPairedSegment.snoc (ExactPairedSegment.snoc (ExactPairedSegment.nil _) h34ArcT3a) hMArcNeutralBack

theorem hMNeutralInFixed (s : Fin 4) : h34Group.run s [1,0]=s := by
  revert s; decide +kernel
theorem hMNeutralOutFixed (s : Fin 4) : h34Group.run s [1,1]=s := by
  revert s; decide +kernel

def hMPredInPrefix (a b : Bool) (k : Nat) : List Nat :=
  h34PredInPrefix a b true false++cycleRepeat [1,0] k
def hMPredOutPrefix (a b : Bool) (k : Nat) : List Nat :=
  h34PredOutPrefix a b true false++cycleRepeat [1,1] k
def hMPredIn (a b : Bool) (k n : Nat) : List Nat :=
  (hMPredInPrefix a b k++List.replicate n 0)++[3]
def hMPredOut (a b : Bool) (k n : Nat) : List Nat :=
  (hMPredOutPrefix a b k++List.replicate n 0)++[3]
def hMU (a b : Bool) (k n : Nat) : Word := ⟨hMPredIn a b k n,slotCenter 0⟩
def hMV (a b : Bool) (k n : Nat) : Word := ⟨hMPredOut a b k n,slotCenter 4⟩

theorem hMPredTrace (a b : Bool) (k n : Nat) :
    MixedTrace hcProfile hcProfile h3iNode13 (hMPredIn a b k n) (hMPredOut a b k n) := by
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
    (cycleRepeat_segment hcProfile hcProfile hMNeutralSegment k) t8
  have t10 := h3r_repeat_unit t9 h3iArc14 n
  have t11 := mixed_trace_more hcProfile hcProfile t10 h3iArc15
  simpa only [hMPredIn,hMPredOut,hMPredInPrefix,hMPredOutPrefix,
    h34PredInPrefix,h34PredOutPrefix,List.append_assoc,List.append_nil] using t11

theorem hMPredFamily (a b : Bool) (k : Nat) : H3RFamily (hMU a b k) (hMV a b k) h3iPred h3iAlt := by
  intro n
  obtain ⟨hl,hx,hy⟩ := h3r_finish (hMPredTrace a b k n) (0 : Fin 11) h3iRow h3i_finAltOne
  refine ⟨?_,hx,rfl,?_,rfl⟩
  · simpa only [hMU,hMV,h3iRow,Option.toList,List.append_nil] using hl
  · simpa only [hMV,h3iRow,Option.toList,List.append_nil,DFA.run_nil] using hy

theorem hMPredMarkStates (a b : Bool) (k n : Nat) :
    h34Group.run h34Group.start (hMU a b k n).pairs=h34Bits a b ∧
    h34Group.run h34Group.start (hMV a b k n).pairs=0 := by
  constructor
  · change h34Group.run h34Group.start (((h34PredInPrefix a b true false++cycleRepeat [1,0] k)++
      List.replicate n 0)++[3])=h34Bits a b
    rw [h34_zero_insert,DFA.run_append,DFA.run_append,cycleRepeat_run_fixed _ _ hMNeutralInFixed]
    simpa only [h34U,h34PredIn,List.replicate_zero,List.append_nil,DFA.run_append] using
      (h34PredStates a b true false 0).1
  · change h34Group.run h34Group.start (((h34PredOutPrefix a b true false++cycleRepeat [1,1] k)++
      List.replicate n 0)++[3])=0
    rw [h34_zero_insert,DFA.run_append,DFA.run_append,cycleRepeat_run_fixed _ _ hMNeutralOutFixed]
    simpa only [h34V,h34PredOut,List.replicate_zero,List.append_nil,DFA.run_append] using
      (h34PredStates a b true false 0).2

theorem hMPredSum (a b : Bool) (k n : Nat) :
    (hMU a b k n).pairs.sum=(h34PredInPrefix a b true false).sum+3+k ∧
    (hMV a b k n).pairs.sum=(h34PredOutPrefix a b true false).sum+3+2*k := by
  constructor <;> simp only [hMU,hMV,hMPredIn,hMPredOut,hMPredInPrefix,hMPredOutPrefix,
    pair_sum_append,cycleRepeat_sum_exact,zeroReplicate_sum,List.sum_cons,List.sum_nil,Nat.add_zero] <;> omega

theorem hMPredLen (a b : Bool) (k n : Nat) :
    (hMU a b k n).pairs.length=(hMPredInPrefix a b k).length+1+n := by
  simp only [hMU,hMPredIn,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  omega

/-- Exact integer defect of THIS family, not just mod9, since every
    selected optional loop and neutral repeat has doubled sum. -/
theorem hMPredExactDefect (a b : Bool) (k n : Nat) :
    (hMV a b k n).pairs.sum+39=2*(hMU a b k n).pairs.sum := by
  rw [(hMPredSum a b k n).1,(hMPredSum a b k n).2]
  cases a <;> cases b <;> simp [h34PredInPrefix,h34PredOutPrefix,h34Opt,pair_sum_append] <;> omega

/-- Uniform positive modulus: any prescribed source residue, chosen
    target mark00, and a compatible target residue with exact family
    affine defect39, for both physical parities. -/
theorem hMPredEdge (m : Nat) (hm : 0<m) (a b : Bool) (s : Fin m) (r : Fin 2) :
    ∃ t : Fin m, (t.val+39)%m=(2*s.val)%m ∧ ∀ B,
      ActionTailEdge (h34MGroup m hm) B (h3iPred,r,pack (h34Bits a b) s)
        (h3iAlt,cellParity r h3iPred.2 h3iAlt.2,pack (0 : Fin 4) t) := by
  obtain ⟨k,_,hk⟩ := parikh_shift_residue m ((h34PredInPrefix a b true false).sum+3) s.val 0 hm s.isLt
  let t : Fin m := ⟨((h34PredOutPrefix a b true false).sum+3+2*k)%m,Nat.mod_lt _ hm⟩
  have hs : ∀ n, (weightedModGroup m hm).run (weightedModGroup m hm).start (hMU a b k n).pairs=s := by
    intro n
    apply Fin.ext
    rw [weightedMod_start_run,(hMPredSum a b k n).1]
    exact hk
  have ht : ∀ n, (weightedModGroup m hm).run (weightedModGroup m hm).start (hMV a b k n).pairs=t := by
    intro n
    apply Fin.ext
    rw [weightedMod_start_run,(hMPredSum a b k n).2]
  refine ⟨t,?_,?_⟩
  · have hd := hMPredExactDefect a b k 0
    rw [(hMPredSum a b k 0).1,(hMPredSum a b k 0).2] at hd
    change ((((h34PredOutPrefix a b true false).sum+3+2*k)%m)+39)%m=(2*s.val)%m
    rw [Nat.mod_add_mod,hd,←Nat.mul_mod_mod,hk]
  · have hlen : ∀ n, n≤(hMU a b k n).pairs.length := by
      intro n
      rw [hMPredLen]
      omega
    apply cofinal_family_signature_edge (h34MGroup m hm) _ _ _ _ (hMPredFamily a b k) hlen r _ _
    intro B
    obtain ⟨n,hn,hr⟩ := parikh_shift_residue 2 ((hMPredInPrefix a b k).length+1) r.val B
      (by decide) r.isLt
    refine ⟨n,hn,?_⟩
    change (parityOf (hMU a b k n).pairs.length,(h34MGroup m hm).run (h34MGroup m hm).start (hMU a b k n).pairs,
      (h34MGroup m hm).run (h34MGroup m hm).start (hMV a b k n).pairs) =
      (r,pack (h34Bits a b) s,pack (0 : Fin 4) t)
    rw [h34M_run,h34M_run,(hMPredMarkStates a b k n).1,(hMPredMarkStates a b k n).2,hs n,ht n]
    have he : parityOf (hMU a b k n).pairs.length=r := by
      apply Fin.ext
      change (hMU a b k n).pairs.length%2=r.val
      rwa [hMPredLen]
    rw [he]

theorem hMPred_all_source_states (m : Nat) (hm : 0<m) (r : Fin 2) (g : Fin (4*m)) :
    ∃ t : Fin m, (t.val+39)%m=(2*(unpack (N := 4) hm g).2.val)%m ∧ ∀ B,
      ActionTailEdge (h34MGroup m hm) B (h3iPred,r,g)
        (h3iAlt,cellParity r h3iPred.2 h3iAlt.2,pack (0 : Fin 4) t) := by
  let sg := unpack (N := 4) hm g
  obtain ⟨a,b,hab⟩ := h34Bits_cover sg.1
  have hg : pack sg.1 sg.2=g := by
    apply Fin.ext
    change g.val/m*m+g.val%m=g.val
    rw [Nat.mul_comm]
    exact Nat.div_add_mod g.val m
  obtain ⟨t,hcos,he⟩ := hMPredEdge m hm a b sg.2 r
  rw [hab,hg] at he
  exact ⟨t,hcos,he⟩

#print axioms weightedModGroup
#print axioms weightedMod_run
#print axioms weightedMod_start_run
#print axioms h34MGroup
#print axioms h34M_run
#print axioms hMArcNeutralBack
#print axioms hMNeutralSegment
#print axioms hMNeutralInFixed
#print axioms hMNeutralOutFixed
#print axioms hMPredInPrefix
#print axioms hMPredOutPrefix
#print axioms hMPredIn
#print axioms hMPredOut
#print axioms hMU
#print axioms hMV
#print axioms hMPredTrace
#print axioms hMPredFamily
#print axioms hMPredMarkStates
#print axioms hMPredSum
#print axioms hMPredLen
#print axioms hMPredExactDefect
#print axioms hMPredEdge
#print axioms hMPred_all_source_states
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
