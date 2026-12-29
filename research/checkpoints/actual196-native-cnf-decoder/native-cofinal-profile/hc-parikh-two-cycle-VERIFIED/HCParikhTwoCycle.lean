import HCParityFullFinal
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000

/-- The selected original C witness anchor and its EXACT correlated
    physical carry/prefix observer nodes. The scalar-selected edges
    are checked individually against the unchanged original MixedArc. -/
def parikhC0 : MixedNode HCStates (223*145) := (1,26250,1606)
def parikhC1 : MixedNode HCStates (223*145) := (1,28449,6285)
def parikhC2 : MixedNode HCStates (223*145) := (1,28448,5993)
def parikhCX : FinalCell HCStates := (parikhC2.2.1,4)
def parikhCY : FinalCell (223*145) := (parikhC2.2.2,7)
def parikhCFinish : FinishRow := ⟨none,7⟩

theorem parikh_C_start_arc : MixedArc hcProfile center2Profile (mixedOrigin hcProfile center2Profile) parikhC0 6 12 := by decide +kernel
theorem parikh_C_entry_arc : MixedArc hcProfile center2Profile parikhC0 parikhC1 1 2 := by decide +kernel
theorem parikh_C_return_arc : MixedArc hcProfile center2Profile parikhC1 parikhC2 0 0 := by decide +kernel
theorem parikh_C_zero_loop : MixedArc hcProfile center2Profile parikhC2 parikhC2 0 0 := by decide +kernel
theorem parikh_C_one_arc : MixedArc hcProfile center2Profile parikhC2 parikhC1 1 2 := by decide +kernel
theorem parikh_C_finish : parikhCFinish∈finishRows parikhC2.1.val 4 := by decide +kernel
theorem parikh_C_lower (r : Fin 2) : hcRankC parikhCY<hcMinRankP parikhCX r := by
  have h : ∀ r : Fin 2, hcRankC parikhCY<hcMinRankP parikhCX r := by decide +kernel
  exact h r

def repeatPair (a b : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => repeatPair a b n ++ [a,b]

def parikhCInput (m n : Nat) : List Nat :=
  ([6,1,0] ++ List.replicate m 0) ++ repeatPair 1 0 n
def parikhCOutput (m n : Nat) : List Nat :=
  ([12,2,0] ++ List.replicate m 0) ++ repeatPair 2 0 n

theorem parikh_zero_trace (m : Nat) :
    MixedTrace hcProfile center2Profile parikhC2 ([6,1,0] ++ List.replicate m 0)
      ([12,2,0] ++ List.replicate m 0) := by
  induction m with
  | zero =>
    exact mixed_trace_more hcProfile center2Profile
      (mixed_trace_more hcProfile center2Profile
        (mixed_trace_more hcProfile center2Profile (mixed_trace_start hcProfile center2Profile)
          parikh_C_start_arc) parikh_C_entry_arc) parikh_C_return_arc
  | succ m ih =>
    have h := mixed_trace_more hcProfile center2Profile ih parikh_C_zero_loop
    simpa only [List.append_assoc,hidden_replicate_snoc] using h

/-- Arbitrarily many independent repetitions of the two returning
    segments, with the SAME joint original carry and observer endpoints. -/
theorem parikh_two_loop_trace (m n : Nat) :
    MixedTrace hcProfile center2Profile parikhC2 (parikhCInput m n) (parikhCOutput m n) := by
  induction n with
  | zero => simpa only [parikhCInput,parikhCOutput,repeatPair,List.append_nil] using parikh_zero_trace m
  | succ n ih =>
    have h := mixed_trace_more hcProfile center2Profile
      (mixed_trace_more hcProfile center2Profile ih parikh_C_one_arc) parikh_C_return_arc
    simpa only [parikhCInput,parikhCOutput,repeatPair,List.append_assoc] using h

def parikhCU (m n : Nat) : Word := ⟨parikhCInput m n,slotCenter 4⟩
def parikhCV (m n : Nat) : Word := ⟨parikhCOutput m n,slotCenter 7⟩

theorem parikh_two_loop_link (m n : Nat) :
    Link (parikhCU m n) (parikhCV m n) := by
  have htr := parikh_two_loop_trace m n
  obtain ⟨_,s,hsv,ht,hExtra,hCenter⟩ :=
    native_finish_rows_sound parikhC2.1.val 4 parikhC2.1.isLt (by decide) parikhCFinish parikh_C_finish
  obtain ⟨k,hk,hw⟩ := trace_backfill rowOnly htr.1 s hsv _ _ (Walk.stop s (slotCenter 4) ht)
  refine (link_iff _ _).2 ⟨k,hk,?_⟩
  have hex : terminalExtra s (slotCenter 4)=none := by simpa only [parikhCFinish] using hExtra.symm
  have hcen : terminalCenter s (slotCenter 4)=slotCenter 7 := by simpa only [parikhCFinish] using hCenter.symm
  simpa only [parikhCU,parikhCV,hex,hcen,Option.toList,List.append_nil] using hw

theorem parikh_two_loop_fixed_cells (m n : Nat) :
    hcProfile.run hcProfile.start (parikhCU m n).pairs=parikhCX.1 ∧
    (parikhCU m n).center=slotCenter parikhCX.2.val ∧
    center2Profile.run center2Profile.start (parikhCV m n).pairs=parikhCY.1 ∧
    (parikhCV m n).center=slotCenter parikhCY.2.val := by
  have h := parikh_two_loop_trace m n
  exact ⟨h.2.1,rfl,h.2.2,rfl⟩

/-- Exact entire Parikh vector of a repeated two-letter physical segment. -/
theorem count_repeat_pair (a b q n : Nat) :
    (repeatPair a b n).count q=n*([a,b] : List Nat).count q := by
  induction n with
  | zero => simp [repeatPair]
  | succ n ih => simp only [repeatPair,List.count_append,ih,Nat.succ_mul]

theorem parikh_input_count (m n q : Nat) :
    (parikhCInput m n).count q=([6,1,0] : List Nat).count q+
      (List.replicate m 0).count q+n*([1,0] : List Nat).count q := by
  simp only [parikhCInput,List.count_append,count_repeat_pair]

theorem parikh_output_count (m n q : Nat) :
    (parikhCOutput m n).count q=([12,2,0] : List Nat).count q+
      (List.replicate m 0).count q+n*([2,0] : List Nat).count q := by
  simp only [parikhCOutput,List.count_append,count_repeat_pair]

theorem parikh_input_basis (m n : Nat) :
    (parikhCInput m n).count 0=1+m+n ∧ (parikhCInput m n).count 1=1+n := by
  constructor
  · rw [parikh_input_count]
    simp [List.count_replicate,List.count_cons]
  · rw [parikh_input_count]
    simp [List.count_replicate,List.count_cons]

theorem parikh_output_basis (m n : Nat) :
    (parikhCOutput m n).count 0=1+m+n ∧ (parikhCOutput m n).count 2=1+n := by
  constructor
  · rw [parikh_output_count]
    simp [List.count_replicate,List.count_cons]
  · rw [parikh_output_count]
    simp [List.count_replicate,List.count_cons]

theorem parikh_input_other_counts (m n q : Nat) (h0 : q≠0) (h1 : q≠1) :
    (parikhCInput m n).count q=([6,1,0] : List Nat).count q := by
  rw [parikh_input_count]
  simp [List.count_replicate,List.count_cons,h0,h1,Ne.symm h0,Ne.symm h1]

theorem parikh_output_other_counts (m n q : Nat) (h0 : q≠0) (h2 : q≠2) :
    (parikhCOutput m n).count q=([12,2,0] : List Nat).count q := by
  rw [parikh_output_count]
  simp [List.count_replicate,List.count_cons,h0,h2,Ne.symm h0,Ne.symm h2]

theorem parikh_independent_basis :
    ([0] : List Nat).count 0 * ([1,0] : List Nat).count 1 =
      ([0] : List Nat).count 1 * ([1,0] : List Nat).count 0 + 1 := by decide

/-- Arbitrarily large parameter with specified additive residue. -/
theorem parikh_shift_residue (p a k B : Nat) (hp : 0<p) (hk : k<p) :
    ∃ n, B≤n ∧ (a+n)%p=k := by
  let t := k+p*(B+a+1)
  have ht : B+a≤t := by
    have h := Nat.mul_le_mul_right (B+a+1) (show 1≤p by omega)
    simp only [Nat.one_mul] at h
    dsimp [t]; omega
  let n := t-a
  refine ⟨n,by dsimp [n]; omega,?_⟩
  have he : a+n=t := by dsimp [n]; omega
  rw [he]
  dsimp [t]
  rw [Nat.add_mod,Nat.mul_mod_right,Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt hk]

def ParikhResidueEq (p : Nat) (u v : List Nat) : Prop :=
  ∀ q : Nat, u.count q%p=v.count q%p

/-- This SPECIFIC physically descending fiber covers every source
    letter-count residue in the independently repeatable 0/1 directions,
    provided all other letter residues match its fixed entrance prefix.
    Every witness is an original physical Link; no claim for other
    residue directions, arbitrary cells or actual 196 occurrence. -/
theorem parikh_C_conditional_matching (p B : Nat) (hp : 0<p) (xs : List Nat)
    (hrest : ∀ q, q≠0 → q≠1 → xs.count q%p=([6,1,0] : List Nat).count q%p) :
    ∃ m n, B≤m ∧ B≤n ∧ ParikhResidueEq p (parikhCU m n).pairs xs ∧
      Link (parikhCU m n) (parikhCV m n) ∧
      hcProfile.run hcProfile.start (parikhCU m n).pairs=parikhCX.1 ∧
      (parikhCU m n).center=slotCenter parikhCX.2.val ∧
      center2Profile.run center2Profile.start (parikhCV m n).pairs=parikhCY.1 ∧
      (parikhCV m n).center=slotCenter parikhCY.2.val ∧
      ∀ r : Fin 2, hcRankC parikhCY<hcMinRankP parikhCX r := by
  obtain ⟨n,hn,h1⟩ := parikh_shift_residue p 1 (xs.count 1%p) B hp (Nat.mod_lt _ hp)
  obtain ⟨m,hm,h0⟩ := parikh_shift_residue p (1+n) (xs.count 0%p) B hp (Nat.mod_lt _ hp)
  refine ⟨m,n,hm,hn,?_,parikh_two_loop_link m n,?_⟩
  · intro q
    change (parikhCInput m n).count q%p=xs.count q%p
    by_cases hq0 : q=0
    · subst q
      rw [(parikh_input_basis m n).1]
      rwa [show 1+m+n=1+n+m by omega]
    by_cases hq1 : q=1
    · subst q
      rwa [(parikh_input_basis m n).2]
    rw [parikh_input_other_counts m n q hq0 hq1]
    exact (hrest q hq0 hq1).symm
  · obtain ⟨a,b,c,d⟩ := parikh_two_loop_fixed_cells m n
    exact ⟨a,b,c,d,parikh_C_lower⟩

theorem repeat_pair_length (a b n : Nat) : (repeatPair a b n).length=2*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [repeatPair,List.length_append,ih,List.length_cons,List.length_nil]; omega

theorem parikh_C_pumped_lengths (m n : Nat) :
    (parikhCU m n).pairs.length=3+m+2*n ∧ (parikhCV m n).pairs.length=3+m+2*n := by
  constructor <;> simp [parikhCU,parikhCV,parikhCInput,parikhCOutput,repeat_pair_length] <;> omega

/-- Exact reachable Parikh cosets for this two-loop FAMILY only, not a
    completeness claim for all paths through the same HC profile cell. -/
theorem parikh_C_family_matching_iff (p B : Nat) (hp : 0<p) (xs : List Nat) :
    (∃ m n, B≤m ∧ B≤n ∧ ParikhResidueEq p (parikhCU m n).pairs xs) ↔
    (∀ q, q≠0 → q≠1 → xs.count q%p=([6,1,0] : List Nat).count q%p) := by
  constructor
  · intro h q h0 h1
    obtain ⟨m,n,_,_,hm⟩ := h
    have hq := hm q
    change (parikhCInput m n).count q%p=xs.count q%p at hq
    rw [parikh_input_other_counts m n q h0 h1] at hq
    exact hq.symm
  · intro h
    obtain ⟨m,n,hm,hn,he,_⟩ := parikh_C_conditional_matching p B hp xs h
    exact ⟨m,n,hm,hn,he⟩

#print axioms parikh_C_start_arc
#print axioms parikh_C_entry_arc
#print axioms parikh_C_return_arc
#print axioms parikh_C_zero_loop
#print axioms parikh_C_one_arc
#print axioms parikh_C_finish
#print axioms parikh_C_lower
#print axioms parikh_zero_trace
#print axioms parikh_two_loop_trace
#print axioms parikh_two_loop_link
#print axioms parikh_two_loop_fixed_cells
#print axioms count_repeat_pair
#print axioms parikh_input_count
#print axioms parikh_output_count
#print axioms parikh_input_basis
#print axioms parikh_output_basis
#print axioms parikh_input_other_counts
#print axioms parikh_output_other_counts
#print axioms parikh_independent_basis
#print axioms parikh_shift_residue
#print axioms parikh_C_conditional_matching
#print axioms repeat_pair_length
#print axioms parikh_C_pumped_lengths
#print axioms parikh_C_family_matching_iff
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
