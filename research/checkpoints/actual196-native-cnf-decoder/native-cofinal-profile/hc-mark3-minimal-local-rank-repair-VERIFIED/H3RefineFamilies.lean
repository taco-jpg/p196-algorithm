import H3RefinePhysicalArcs
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 3000
set_option maxHeartbeats 5000000

/-- Literal correlated ORIGINAL paired nodes, both observers are full HC.
    Selected local region only; no completeness/global coverage claim. -/

theorem h3r_repeat_unit {a : MixedNode HCStates HCStates} {xs ys : List Nat}
    {q o : Nat} (ht : MixedTrace hcProfile hcProfile a xs ys)
    (ha : MixedArc hcProfile hcProfile a a q o) (n : Nat) :
    MixedTrace hcProfile hcProfile a (xs++List.replicate n q) (ys++List.replicate n o) := by
  induction n with
  | zero => simpa only [List.replicate_zero,List.append_nil] using ht
  | succ n ih =>
    rw [List.replicate_succ' (n:=n) (a:=q),List.replicate_succ' (n:=n) (a:=o)]
    simpa only [List.append_assoc] using mixed_trace_more hcProfile hcProfile ih ha

theorem h3r_repeat_pair {a b : MixedNode HCStates HCStates} {xs ys : List Nat}
    {q q' o o' : Nat} (ht : MixedTrace hcProfile hcProfile a xs ys)
    (h1 : MixedArc hcProfile hcProfile a b q o)
    (h2 : MixedArc hcProfile hcProfile b a q' o') (n : Nat) :
    MixedTrace hcProfile hcProfile a (xs++repeatPair q q' n) (ys++repeatPair o o' n) := by
  induction n with
  | zero => simpa only [repeatPair,List.append_nil] using ht
  | succ n ih =>
    simpa only [repeatPair,List.append_assoc] using
      mixed_trace_more hcProfile hcProfile (mixed_trace_more hcProfile hcProfile ih h1) h2

theorem h3r_finish {a : MixedNode HCStates HCStates} {xs ys : List Nat}
    (ht : MixedTrace hcProfile hcProfile a xs ys) (z : Fin 11)
    (row : FinishRow) (hr : row∈finishRows a.1.val z.val) :
    Link ⟨xs,slotCenter z.val⟩ ⟨ys++row.extra.toList,slotCenter row.slot⟩ ∧
      hcProfile.run hcProfile.start xs=a.2.1 ∧
      hcProfile.run hcProfile.start (ys++row.extra.toList)=hcProfile.run a.2.2 row.extra.toList := by
  refine ⟨?_,ht.2.1,?_⟩
  · obtain ⟨_,s,hsv,htf,hExtra,hCenter⟩ :=
      native_finish_rows_sound a.1.val z.val a.1.isLt z.isLt row hr
    obtain ⟨k,hk,hw⟩ := trace_backfill rowOnly ht.1 s hsv _ _ (Walk.stop s (slotCenter z.val) htf)
    refine (link_iff _ _).2 ⟨k,hk,?_⟩
    rw [hExtra,hCenter]
    simpa only [List.append_nil] using hw
  · rw [DFA.run_append,ht.2.2]

def h3rCell0 : FinalCell HCStates := (14357, 4)
def h3rCell1 : FinalCell HCStates := (27278, 7)
def h3rCell2 : FinalCell HCStates := (335045, 3)
def h3rCell3 : FinalCell HCStates := (35098, 6)
def h3rCell4 : FinalCell HCStates := (392794, 0)
def h3rCell5 : FinalCell HCStates := (81800, 1)

/-- Correctness of a whole cofinal family parameter, before parity
    selection. Exact full-HC states and both physical terminal centers. -/
def H3RFamily (U V : Nat → Word) (x y : FinalCell HCStates) : Prop :=
  ∀ n, Link (U n) (V n) ∧ hcProfile.run hcProfile.start (U n).pairs=x.1 ∧
    (U n).center=slotCenter x.2.val ∧ hcProfile.run hcProfile.start (V n).pairs=y.1 ∧
    (V n).center=slotCenter y.2.val

def h3rInE1 (n : Nat) : List Nat := ([1,0]++List.replicate n 0)++[3]
def h3rOutE1 (n : Nat) : List Nat := ([2,0]++List.replicate n 0)++[6]
def h3rRowE1 : FinishRow := ⟨none,7⟩
def h3rUE1 (n : Nat) : Word := ⟨h3rInE1 n,slotCenter 4⟩
def h3rVE1 (n : Nat) : Word := ⟨h3rOutE1 n++(h3rRowE1).extra.toList,slotCenter 7⟩
theorem h3r_finE1 : h3rRowE1∈finishRows h3rNode3.1.val 4 := by decide +kernel
theorem h3r_traceE1 (n : Nat) :
    MixedTrace hcProfile hcProfile h3rNode3 (h3rInE1 n) (h3rOutE1 n) := by
  have t0 := mixed_trace_start hcProfile hcProfile
  have t1 := mixed_trace_more hcProfile hcProfile t0 h3rArc0
  have t2 := mixed_trace_more hcProfile hcProfile t1 h3rArc1
  have t3 := h3r_repeat_unit t2 h3rArc2 n
  have t4 := mixed_trace_more hcProfile hcProfile t3 h3rArc3
  simpa only [h3rInE1,h3rOutE1,List.append_assoc,List.append_nil] using t4
theorem h3r_familyE1 : H3RFamily h3rUE1 h3rVE1 h3rCell0 h3rCell1 := by
  intro n
  obtain ⟨hl,hx,hy⟩ := h3r_finish (h3r_traceE1 n) (4 : Fin 11) h3rRowE1 h3r_finE1
  exact ⟨hl,hx,rfl,hy,rfl⟩

def h3rInE2 (n : Nat) : List Nat := ([2,4,9]++List.replicate n 9)++[17,6]
def h3rOutE2 (n : Nat) : List Nat := ([4,9,9]++List.replicate n 9)++[14,14]
def h3rRowE2 : FinishRow := ⟨none,3⟩
def h3rUE2 (n : Nat) : Word := ⟨h3rInE2 n,slotCenter 7⟩
def h3rVE2 (n : Nat) : Word := ⟨h3rOutE2 n++(h3rRowE2).extra.toList,slotCenter 3⟩
theorem h3r_finE2 : h3rRowE2∈finishRows h3rNode8.1.val 7 := by decide +kernel
theorem h3r_traceE2 (n : Nat) :
    MixedTrace hcProfile hcProfile h3rNode8 (h3rInE2 n) (h3rOutE2 n) := by
  have t0 := mixed_trace_start hcProfile hcProfile
  have t1 := mixed_trace_more hcProfile hcProfile t0 h3rArc4
  have t2 := mixed_trace_more hcProfile hcProfile t1 h3rArc5
  have t3 := mixed_trace_more hcProfile hcProfile t2 h3rArc6
  have t4 := h3r_repeat_unit t3 h3rArc7 n
  have t5 := mixed_trace_more hcProfile hcProfile t4 h3rArc8
  have t6 := mixed_trace_more hcProfile hcProfile t5 h3rArc9
  simpa only [h3rInE2,h3rOutE2,List.append_assoc,List.append_nil] using t6
theorem h3r_familyE2 : H3RFamily h3rUE2 h3rVE2 h3rCell1 h3rCell2 := by
  intro n
  obtain ⟨hl,hx,hy⟩ := h3r_finish (h3r_traceE2 n) (7 : Fin 11) h3rRowE2 h3r_finE2
  exact ⟨hl,hx,rfl,hy,rfl⟩

def h3rInE3 (n : Nat) : List Nat := ([4,9]++List.replicate n 9)++[14,14]
def h3rOutE3 (n : Nat) : List Nat := ([9,9]++List.replicate n 9)++[9,9]
def h3rRowE3 : FinishRow := ⟨none,6⟩
def h3rUE3 (n : Nat) : Word := ⟨h3rInE3 n,slotCenter 3⟩
def h3rVE3 (n : Nat) : Word := ⟨h3rOutE3 n++(h3rRowE3).extra.toList,slotCenter 6⟩
theorem h3r_finE3 : h3rRowE3∈finishRows h3rNode12.1.val 3 := by decide +kernel
theorem h3r_traceE3 (n : Nat) :
    MixedTrace hcProfile hcProfile h3rNode12 (h3rInE3 n) (h3rOutE3 n) := by
  have t0 := mixed_trace_start hcProfile hcProfile
  have t1 := mixed_trace_more hcProfile hcProfile t0 h3rArc10
  have t2 := mixed_trace_more hcProfile hcProfile t1 h3rArc11
  have t3 := h3r_repeat_unit t2 h3rArc12 n
  have t4 := mixed_trace_more hcProfile hcProfile t3 h3rArc13
  have t5 := mixed_trace_more hcProfile hcProfile t4 h3rArc14
  simpa only [h3rInE3,h3rOutE3,List.append_assoc,List.append_nil] using t5
theorem h3r_familyE3 : H3RFamily h3rUE3 h3rVE3 h3rCell2 h3rCell3 := by
  intro n
  obtain ⟨hl,hx,hy⟩ := h3r_finish (h3r_traceE3 n) (3 : Fin 11) h3rRowE3 h3r_finE3
  exact ⟨hl,hx,rfl,hy,rfl⟩

def h3rInE4 (n : Nat) : List Nat := ([9,9]++List.replicate n 9)++[]
def h3rOutE4 (n : Nat) : List Nat := ([10,9]++List.replicate n 9)++[]
def h3rRowE4 : FinishRow := ⟨some 0,0⟩
def h3rUE4 (n : Nat) : Word := ⟨h3rInE4 n,slotCenter 6⟩
def h3rVE4 (n : Nat) : Word := ⟨h3rOutE4 n++(h3rRowE4).extra.toList,slotCenter 0⟩
theorem h3r_finE4 : h3rRowE4∈finishRows h3rNode14.1.val 6 := by decide +kernel
theorem h3r_traceE4 (n : Nat) :
    MixedTrace hcProfile hcProfile h3rNode14 (h3rInE4 n) (h3rOutE4 n) := by
  have t0 := mixed_trace_start hcProfile hcProfile
  have t1 := mixed_trace_more hcProfile hcProfile t0 h3rArc15
  have t2 := mixed_trace_more hcProfile hcProfile t1 h3rArc16
  have t3 := h3r_repeat_unit t2 h3rArc17 n
  simpa only [h3rInE4,h3rOutE4,List.append_assoc,List.append_nil] using t3
theorem h3r_familyE4 : H3RFamily h3rUE4 h3rVE4 h3rCell3 h3rCell4 := by
  intro n
  obtain ⟨hl,hx,hy⟩ := h3r_finish (h3r_traceE4 n) (6 : Fin 11) h3rRowE4 h3r_finE4
  exact ⟨hl,hx,rfl,hy,rfl⟩

def h3rInE5Odd (n : Nat) : List Nat := ([10,18]++repeatPair 0 18 n)++[0]
def h3rOutE5Odd (n : Nat) : List Nat := ([1,10]++repeatPair 9 9 n)++[9]
def h3rRowE5Odd : FinishRow := ⟨none,1⟩
def h3rUE5Odd (n : Nat) : Word := ⟨h3rInE5Odd n,slotCenter 0⟩
def h3rVE5Odd (n : Nat) : Word := ⟨h3rOutE5Odd n++(h3rRowE5Odd).extra.toList,slotCenter 1⟩
theorem h3r_finE5Odd : h3rRowE5Odd∈finishRows h3rNode18.1.val 0 := by decide +kernel
theorem h3r_traceE5Odd (n : Nat) :
    MixedTrace hcProfile hcProfile h3rNode18 (h3rInE5Odd n) (h3rOutE5Odd n) := by
  have t0 := mixed_trace_start hcProfile hcProfile
  have t1 := mixed_trace_more hcProfile hcProfile t0 h3rArc18
  have t2 := mixed_trace_more hcProfile hcProfile t1 h3rArc19
  have t3 := h3r_repeat_pair t2 h3rArc20 h3rArc21 n
  have t4 := mixed_trace_more hcProfile hcProfile t3 h3rArc22
  simpa only [h3rInE5Odd,h3rOutE5Odd,List.append_assoc,List.append_nil] using t4
theorem h3r_familyE5Odd : H3RFamily h3rUE5Odd h3rVE5Odd h3rCell4 h3rCell5 := by
  intro n
  obtain ⟨hl,hx,hy⟩ := h3r_finish (h3r_traceE5Odd n) (0 : Fin 11) h3rRowE5Odd h3r_finE5Odd
  exact ⟨hl,hx,rfl,hy,rfl⟩

def h3rInE5Even (n : Nat) : List Nat := ([10,18,0,1,18]++repeatPair 0 18 n)++[0]
def h3rOutE5Even (n : Nat) : List Nat := ([1,10,9,1,10]++repeatPair 9 9 n)++[9]
def h3rRowE5Even : FinishRow := ⟨none,1⟩
def h3rUE5Even (n : Nat) : Word := ⟨h3rInE5Even n,slotCenter 0⟩
def h3rVE5Even (n : Nat) : Word := ⟨h3rOutE5Even n++(h3rRowE5Even).extra.toList,slotCenter 1⟩
theorem h3r_finE5Even : h3rRowE5Even∈finishRows h3rNode18.1.val 0 := by decide +kernel
theorem h3r_traceE5Even (n : Nat) :
    MixedTrace hcProfile hcProfile h3rNode18 (h3rInE5Even n) (h3rOutE5Even n) := by
  have t0 := mixed_trace_start hcProfile hcProfile
  have t1 := mixed_trace_more hcProfile hcProfile t0 h3rArc18
  have t2 := mixed_trace_more hcProfile hcProfile t1 h3rArc19
  have t3 := mixed_trace_more hcProfile hcProfile t2 h3rArc22
  have t4 := mixed_trace_more hcProfile hcProfile t3 h3rArc23
  have t5 := mixed_trace_more hcProfile hcProfile t4 h3rArc24
  have t6 := h3r_repeat_pair t5 h3rArc20 h3rArc21 n
  have t7 := mixed_trace_more hcProfile hcProfile t6 h3rArc22
  simpa only [h3rInE5Even,h3rOutE5Even,List.append_assoc,List.append_nil] using t7
theorem h3r_familyE5Even : H3RFamily h3rUE5Even h3rVE5Even h3rCell4 h3rCell5 := by
  intro n
  obtain ⟨hl,hx,hy⟩ := h3r_finish (h3r_traceE5Even n) (0 : Fin 11) h3rRowE5Even h3r_finE5Even
  exact ⟨hl,hx,rfl,hy,rfl⟩

#print axioms h3r_repeat_unit
#print axioms h3r_repeat_pair
#print axioms h3r_finish
#print axioms h3r_finE1
#print axioms h3r_traceE1
#print axioms h3r_familyE1
#print axioms h3r_finE2
#print axioms h3r_traceE2
#print axioms h3r_familyE2
#print axioms h3r_finE3
#print axioms h3r_traceE3
#print axioms h3r_familyE3
#print axioms h3r_finE4
#print axioms h3r_traceE4
#print axioms h3r_familyE4
#print axioms h3r_finE5Odd
#print axioms h3r_traceE5Odd
#print axioms h3r_familyE5Odd
#print axioms h3r_finE5Even
#print axioms h3r_traceE5Even
#print axioms h3r_familyE5Even
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
