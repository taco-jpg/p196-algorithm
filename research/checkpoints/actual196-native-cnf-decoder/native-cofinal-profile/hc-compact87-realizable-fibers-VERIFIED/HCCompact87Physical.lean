import HCCompact87Cone
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 5000000

/-- Nine exact joint physical nodes over the five-state compact
    backward grammar: two entrance/recurring variants where needed.
    The single original shared carry state is included in every node. -/
def core87Node (i : Fin 9) : MixedNode HCStates (223*145) :=
  match i.val with
  | 0 => (0,0,0)
  | 1 => (12,21899,1460)
  | 2 => (12,24074,1460)
  | 3 => (23,108204,5993)
  | 4 => (23,108266,1460)
  | 5 => (34,112399,1460)
  | 6 => (34,112484,5993)
  | 7 => (1,368985,1460)
  | _ => (1,368908,5993)

def core87Compact (i : Fin 9) : Fin 223 :=
  match i.val with
  | 0 => 0
  | 1 => 5
  | 2 => 5
  | 3 => 25
  | 4 => 25
  | 5 => 26
  | 6 => 26
  | _ => 87

def core87Next (i : Fin 9) (q : Nat) : Fin 9 :=
  match i.val with
  | 0 => 1
  | 1 => if q=10 then 3 else 5
  | 2 => if q=10 then 3 else 5
  | 3 => 7
  | 4 => 7
  | 5 => if q=9 then 6 else 4
  | 6 => if q=9 then 6 else 4
  | _ => if q=0 then 8 else 2

def core87Output (q : Nat) : Nat := if q=5 ∨ q=15 then 11 else 0

def Core87PhysicalGate (i : Fin 9) (q : Fin 19) : Prop :=
    Compact87Core (compact.step (core87Compact i) q.val) →
    core87Compact (core87Next i q.val)=compact.step (core87Compact i) q.val ∧
    MixedArc hcProfile center2Profile (core87Node i) (core87Node (core87Next i q.val)) q.val (core87Output q.val)
instance (i : Fin 9) (q : Fin 19) : Decidable (Core87PhysicalGate i q) := by
  unfold Core87PhysicalGate
  infer_instance

theorem core87_physical_gate_0 : ∀ q : Fin 19, Core87PhysicalGate 0 q := by decide +kernel
theorem core87_physical_gate_1 : ∀ q : Fin 19, Core87PhysicalGate 1 q := by decide +kernel
theorem core87_physical_gate_2 : ∀ q : Fin 19, Core87PhysicalGate 2 q := by decide +kernel
theorem core87_physical_gate_3 : ∀ q : Fin 19, Core87PhysicalGate 3 q := by decide +kernel
theorem core87_physical_gate_4 : ∀ q : Fin 19, Core87PhysicalGate 4 q := by decide +kernel
theorem core87_physical_gate_5 : ∀ q : Fin 19, Core87PhysicalGate 5 q := by decide +kernel
theorem core87_physical_gate_6 : ∀ q : Fin 19, Core87PhysicalGate 6 q := by decide +kernel
theorem core87_physical_gate_7 : ∀ q : Fin 19, Core87PhysicalGate 7 q := by decide +kernel
theorem core87_physical_gate_8 : ∀ q : Fin 19, Core87PhysicalGate 8 q := by decide +kernel

theorem core87_physical_gate (i : Fin 9) (q : Fin 19) : Core87PhysicalGate i q := by
  have h : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 := by omega
  rcases h with h | h | h | h | h | h | h | h | h
  · have hi : i = (0 : Fin 9) := Fin.ext h
    subst i
    exact core87_physical_gate_0 q
  · have hi : i = (1 : Fin 9) := Fin.ext h
    subst i
    exact core87_physical_gate_1 q
  · have hi : i = (2 : Fin 9) := Fin.ext h
    subst i
    exact core87_physical_gate_2 q
  · have hi : i = (3 : Fin 9) := Fin.ext h
    subst i
    exact core87_physical_gate_3 q
  · have hi : i = (4 : Fin 9) := Fin.ext h
    subst i
    exact core87_physical_gate_4 q
  · have hi : i = (5 : Fin 9) := Fin.ext h
    subst i
    exact core87_physical_gate_5 q
  · have hi : i = (6 : Fin 9) := Fin.ext h
    subst i
    exact core87_physical_gate_6 q
  · have hi : i = (7 : Fin 9) := Fin.ext h
    subst i
    exact core87_physical_gate_7 q
  · have hi : i = (8 : Fin 9) := Fin.ext h
    subst i
    exact core87_physical_gate_8 q

theorem core87_endpoint (i : Fin 9) (h : core87Compact i=87) : core87Next i 0=8 := by
  have hh : ∀ i : Fin 9, core87Compact i=87 → core87Next i 0=8 := by decide
  exact hh i h

theorem core87_zero_step : compact.step 87 0=87 := by decide
theorem core87_zero_loop :
    MixedArc hcProfile center2Profile (core87Node 8) (core87Node 8) 0 0 := by decide +kernel

/-- Every alphabet-valid path reaching the exact compact backward cone
    lifts to a literal original joint trace, reading THE SAME input word.
    No Parikh abstraction or independent carries. -/
theorem core87_trace_reverse (zs : List Nat) (hv : ∀ q∈zs.reverse,q<19)
    (hc : Compact87Core (compact.run compact.start zs.reverse)) :
    ∃ i : Fin 9, core87Compact i=compact.run compact.start zs.reverse ∧
      MixedTrace hcProfile center2Profile (core87Node i) zs.reverse (zs.reverse.map core87Output) ∧
      ∀ q∈zs.reverse, Compact87Letter q := by
  induction zs with
  | nil =>
    exact ⟨0,rfl,mixed_trace_start hcProfile center2Profile,by simp⟩
  | cons q qs ih =>
    have hq : q<19 := hv q (by simp)
    have hp : ∀ r∈qs.reverse,r<19 := fun r hr => hv r (by simp [hr])
    have hstep : Compact87Core (compact.step (compact.run compact.start qs.reverse) q) := by
      simpa only [List.reverse_cons,DFA.run_append,DFA.run_singleton] using hc
    obtain ⟨hprev,hletter⟩ := compact87_predecessor _ q hq hstep
    obtain ⟨i,hi,ht,hletters⟩ := ih hp hprev
    have hguard : Compact87Core (compact.step (core87Compact i) q) := by rwa [hi]
    obtain ⟨hn,ha⟩ := core87_physical_gate i ⟨q,hq⟩ hguard
    refine ⟨core87Next i q,?_,?_,?_⟩
    · simpa only [List.reverse_cons,DFA.run_append,DFA.run_singleton,hi] using hn
    · simpa only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil] using mixed_trace_more hcProfile center2Profile ht ha
    · intro r hr
      rw [List.reverse_cons,List.mem_append,List.mem_singleton] at hr
      rcases hr with hr|hr
      · exact hletters r hr
      · rwa [hr]

theorem core87_trace (xs : List Nat) (hv : ∀ q∈xs,q<19)
    (hc : Compact87Core (compact.run compact.start xs)) :
    ∃ i : Fin 9, core87Compact i=compact.run compact.start xs ∧
      MixedTrace hcProfile center2Profile (core87Node i) xs (xs.map core87Output) ∧
      ∀ q∈xs, Compact87Letter q := by
  simpa only [List.reverse_reverse] using core87_trace_reverse xs.reverse
    (by simpa only [List.reverse_reverse] using hv) (by simpa only [List.reverse_reverse] using hc)

theorem core87_alphabet (xs : List Nat) (hv : ∀ q∈xs,q<19)
    (hc : compact.run compact.start xs=87) : ∀ q∈xs, Compact87Letter q := by
  have h : Compact87Core (compact.run compact.start xs) := by rw [hc]; decide
  obtain ⟨_,_,_,hl⟩ := core87_trace xs hv h
  exact hl

theorem core87_suffix_trace (xs : List Nat) (hv : ∀ q∈xs,q<19)
    (hc : compact.run compact.start xs=87) (n : Nat) :
    MixedTrace hcProfile center2Profile (core87Node 8)
      (xs++List.replicate (n+1) 0) (xs.map core87Output++List.replicate (n+1) 0) := by
  induction n with
  | zero =>
    have h : Compact87Core (compact.run compact.start xs) := by rw [hc]; decide
    obtain ⟨i,hi,ht,_⟩ := core87_trace xs hv h
    have he : core87Compact i=87 := hi.trans hc
    have hguard : Compact87Core (compact.step (core87Compact i) 0) := by rw [he,core87_zero_step]; decide
    obtain ⟨_,ha⟩ := core87_physical_gate i ⟨0,by decide⟩ hguard
    rw [core87_endpoint i he] at ha
    exact mixed_trace_more hcProfile center2Profile ht ha
  | succ n ih =>
    simpa only [List.append_assoc,hidden_replicate_snoc] using mixed_trace_more hcProfile center2Profile ih core87_zero_loop

def core87CX : FinalCell HCStates := ((core87Node 8).2.1,4)
def core87CY : FinalCell (223*145) := ((core87Node 8).2.2,7)
def core87Finish : FinishRow := ⟨none,7⟩
def core87U (xs : List Nat) (n : Nat) : Word := ⟨xs++List.replicate (n+1) 0,slotCenter 4⟩
def core87V (xs : List Nat) (n : Nat) : Word := ⟨xs.map core87Output++List.replicate (n+1) 0,slotCenter 7⟩

theorem core87_packed : core87CX.1=hcPack 87 21 28 := by decide
theorem core87_finish : core87Finish∈finishRows (core87Node 8).1.val 4 := by decide +kernel
theorem core87_lower (r : Fin 2) : hcRankC core87CY<hcMinRankP core87CX r := by
  have h : ∀ r : Fin 2, hcRankC core87CY<hcMinRankP core87CX r := by decide +kernel
  exact h r

/-- Every physical-alphabet compact87 word can be extended, with JUST
    a nonempty zero suffix, into one fixed original physical descending
    cell. Every original prefix letter is retained in its original order. -/
theorem core87_suffix_link (xs : List Nat) (hv : ∀ q∈xs,q<19)
    (hc : compact.run compact.start xs=87) (n : Nat) :
    Link (core87U xs n) (core87V xs n) ∧
      hcProfile.run hcProfile.start (core87U xs n).pairs=core87CX.1 ∧
      (core87U xs n).center=slotCenter core87CX.2.val ∧
      center2Profile.run center2Profile.start (core87V xs n).pairs=core87CY.1 ∧
      (core87V xs n).center=slotCenter core87CY.2.val := by
  have htr := core87_suffix_trace xs hv hc n
  refine ⟨?_,htr.2.1,rfl,htr.2.2,rfl⟩
  obtain ⟨_,s,hsv,ht,hExtra,hCenter⟩ :=
    native_finish_rows_sound (core87Node 8).1.val 4 (core87Node 8).1.isLt (by decide) core87Finish core87_finish
  obtain ⟨k,hk,hw⟩ := trace_backfill rowOnly htr.1 s hsv _ _ (Walk.stop s (slotCenter 4) ht)
  refine (link_iff _ _).2 ⟨k,hk,?_⟩
  have hex : terminalExtra s (slotCenter 4)=none := by simpa only [core87Finish] using hExtra.symm
  have hcen : terminalCenter s (slotCenter 4)=slotCenter 7 := by simpa only [core87Finish] using hCenter.symm
  simpa only [core87U,core87V,hex,hcen,Option.toList,List.append_nil] using hw

#print axioms core87_physical_gate_0
#print axioms core87_physical_gate_1
#print axioms core87_physical_gate_2
#print axioms core87_physical_gate_3
#print axioms core87_physical_gate_4
#print axioms core87_physical_gate_5
#print axioms core87_physical_gate_6
#print axioms core87_physical_gate_7
#print axioms core87_physical_gate_8
#print axioms core87_physical_gate
#print axioms core87_endpoint
#print axioms core87_zero_step
#print axioms core87_zero_loop
#print axioms core87_trace_reverse
#print axioms core87_trace
#print axioms core87_alphabet
#print axioms core87_suffix_trace
#print axioms core87_packed
#print axioms core87_finish
#print axioms core87_lower
#print axioms core87_suffix_link
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
