import H34Actual714Cutoff
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
variable {N K : Nat}

/-- Exact potential on the original 45 row states, derived by
    candidate discovery and independently checked on EVERY row arc. -/
def pairedMod9Potential (i : Nat) : Nat :=
  [0,0,0,8,7,6,5,4,3,2,1,0,1,1,0,8,7,6,5,4,3,2,1,8,8,7,6,5,4,3,2,1,0,8,0,0,8,7,6,5,4,3,2,1,0].getD i 0

def pairedMod9Gate (i q : Nat) : Bool :=
  (stepRows i q).all (fun zo => decide (zo.2<19 ∧
    (zo.2+pairedMod9Potential i)%9=(2*q+pairedMod9Potential zo.1)%9))

theorem paired_mod9_gate00 : ∀ a : Fin 5, ∀ q : Fin 19, pairedMod9Gate (a.val+0) q.val=true := by decide +kernel
theorem paired_mod9_gate05 : ∀ a : Fin 5, ∀ q : Fin 19, pairedMod9Gate (a.val+5) q.val=true := by decide +kernel
theorem paired_mod9_gate10 : ∀ a : Fin 5, ∀ q : Fin 19, pairedMod9Gate (a.val+10) q.val=true := by decide +kernel
theorem paired_mod9_gate15 : ∀ a : Fin 5, ∀ q : Fin 19, pairedMod9Gate (a.val+15) q.val=true := by decide +kernel
theorem paired_mod9_gate20 : ∀ a : Fin 5, ∀ q : Fin 19, pairedMod9Gate (a.val+20) q.val=true := by decide +kernel
theorem paired_mod9_gate25 : ∀ a : Fin 5, ∀ q : Fin 19, pairedMod9Gate (a.val+25) q.val=true := by decide +kernel
theorem paired_mod9_gate30 : ∀ a : Fin 5, ∀ q : Fin 19, pairedMod9Gate (a.val+30) q.val=true := by decide +kernel
theorem paired_mod9_gate35 : ∀ a : Fin 5, ∀ q : Fin 19, pairedMod9Gate (a.val+35) q.val=true := by decide +kernel
theorem paired_mod9_gate40 : ∀ a : Fin 5, ∀ q : Fin 19, pairedMod9Gate (a.val+40) q.val=true := by decide +kernel

theorem paired_mod9_gate_all (i : Fin 45) (q : Fin 19) : pairedMod9Gate i.val q.val=true := by
  by_cases h0 : i.val<5
  · have hi : i.val-0<5 := by omega
    have he : i.val-0+0=i.val := by omega
    simpa only [he] using paired_mod9_gate00 ⟨i.val-0,hi⟩ q
  by_cases h5 : i.val<10
  · have hi : i.val-5<5 := by omega
    have he : i.val-5+5=i.val := by omega
    simpa only [he] using paired_mod9_gate05 ⟨i.val-5,hi⟩ q
  by_cases h10 : i.val<15
  · have hi : i.val-10<5 := by omega
    have he : i.val-10+10=i.val := by omega
    simpa only [he] using paired_mod9_gate10 ⟨i.val-10,hi⟩ q
  by_cases h15 : i.val<20
  · have hi : i.val-15<5 := by omega
    have he : i.val-15+15=i.val := by omega
    simpa only [he] using paired_mod9_gate15 ⟨i.val-15,hi⟩ q
  by_cases h20 : i.val<25
  · have hi : i.val-20<5 := by omega
    have he : i.val-20+20=i.val := by omega
    simpa only [he] using paired_mod9_gate20 ⟨i.val-20,hi⟩ q
  by_cases h25 : i.val<30
  · have hi : i.val-25<5 := by omega
    have he : i.val-25+25=i.val := by omega
    simpa only [he] using paired_mod9_gate25 ⟨i.val-25,hi⟩ q
  by_cases h30 : i.val<35
  · have hi : i.val-30<5 := by omega
    have he : i.val-30+30=i.val := by omega
    simpa only [he] using paired_mod9_gate30 ⟨i.val-30,hi⟩ q
  by_cases h35 : i.val<40
  · have hi : i.val-35<5 := by omega
    have he : i.val-35+35=i.val := by omega
    simpa only [he] using paired_mod9_gate35 ⟨i.val-35,hi⟩ q
  have hi : i.val-40<5 := by have := i.isLt; omega
  have he : i.val-40+40=i.val := by omega
  simpa only [he] using paired_mod9_gate40 ⟨i.val-40,hi⟩ q


theorem paired_mod9_arc (R : DFA N) (S : DFA K) {a b : MixedNode N K} {q o : Nat}
    (he : MixedArc R S a b q o) :
    o<19 ∧ (o+pairedMod9Potential a.1.val)%9=(2*q+pairedMod9Potential b.1.val)%9 := by
  have hg := paired_mod9_gate_all a.1 ⟨q,he.1⟩
  have hr := List.all_eq_true.mp hg (b.1.val,o) he.2.1
  exact of_decide_eq_true hr

/-- Literal original paired segment with every exact intermediate
    carry and both observer states. This is a closed path only when
    the endpoints agree; arbitrary input/output word pairs do not qualify. -/
inductive ExactPairedSegment (R : DFA N) (S : DFA K) :
    MixedNode N K → MixedNode N K → List Nat → List Nat → Prop
  | nil (a) : ExactPairedSegment R S a a [] []
  | snoc {a b c xs ys q o} :
      ExactPairedSegment R S a b xs ys → MixedArc R S b c q o →
        ExactPairedSegment R S a c (xs++[q]) (ys++[o])

theorem exact_segment_extend (R : DFA N) (S : DFA K)
    {a b : MixedNode N K} {xs ys u v : List Nat}
    (h : ExactPairedSegment R S a b u v) (ht : MixedTrace R S a xs ys) :
    MixedTrace R S b (xs++u) (ys++v) := by
  induction h with
  | nil => simpa using ht
  | snoc _ he ih =>
    simpa only [List.append_assoc] using mixed_trace_more R S ih he

theorem exact_segment_append (R : DFA N) (S : DFA K)
    {a b c : MixedNode N K} {u v x y : List Nat}
    (h1 : ExactPairedSegment R S a b u v)
    (h2 : ExactPairedSegment R S b c x y) :
    ExactPairedSegment R S a c (u++x) (v++y) := by
  induction h2 with
  | nil => simpa using h1
  | snoc _ he ih =>
    simpa only [List.append_assoc] using ExactPairedSegment.snoc ih he

theorem exact_segment_alphabet (R : DFA N) (S : DFA K)
    {a b : MixedNode N K} {xs ys : List Nat} (h : ExactPairedSegment R S a b xs ys) :
    (∀ q∈xs,q<19) ∧ (∀ o∈ys,o<19) := by
  induction h with
  | nil => simp
  | snoc _ he ih =>
    have ho := (paired_mod9_arc R S he).1
    constructor
    · intro q hq
      rcases List.mem_append.mp hq with hm|hm
      · exact ih.1 _ hm
      · simp only [List.mem_singleton] at hm
        simpa only [hm] using he.1
    · intro o hm
      rcases List.mem_append.mp hm with hm|hm
      · exact ih.2 _ hm
      · simp only [List.mem_singleton] at hm
        simpa only [hm] using ho

theorem pair_sum_append (xs ys : List Nat) : (xs++ys).sum=xs.sum+ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_assoc]

/-- Mod9 conservation for ALL exact original segments. The proof is
    induction over literal original arcs, not a finite-length experiment. -/
theorem exact_segment_mod9 (R : DFA N) (S : DFA K)
    {a b : MixedNode N K} {xs ys : List Nat} (h : ExactPairedSegment R S a b xs ys) :
    xs.length=ys.length ∧
      (ys.sum+pairedMod9Potential a.1.val)%9=(2*xs.sum+pairedMod9Potential b.1.val)%9 := by
  induction h with
  | nil => simp
  | snoc _ he ih =>
    have ha := (paired_mod9_arc R S he).2
    constructor
    · simp only [List.length_append,List.length_singleton,ih.1]
    · simp only [pair_sum_append,List.sum_cons,List.sum_nil,Nat.add_zero]
      have hi := ih.2
      omega

/-- Returning cycle: exact equal physical lengths and doubled
    digit-sum residue, independent of the two attached DFAs. -/
theorem exact_cycle_mod9 (R : DFA N) (S : DFA K)
    {a : MixedNode N K} {xs ys : List Nat} (h : ExactPairedSegment R S a a xs ys) :
    xs.length=ys.length ∧ ys.sum%9=(2*xs.sum)%9 := by
  obtain ⟨hl,hm⟩ := exact_segment_mod9 R S h
  exact ⟨hl,by omega⟩

/-- Finite abelian additive digit-sum observer modulo nine. -/
def weighted9Group : DFA 9 where
  positive := by decide
  step s q := ⟨(s.val+q)%9,Nat.mod_lt _ (by decide)⟩
  final _ _ := false

theorem weighted9_abelian : AbelianLetterAction weighted9Group := by
  constructor
  · intro q _ a b he
    have h := congrArg Fin.val he
    change (a.val+q)%9=(b.val+q)%9 at h
    apply Fin.ext
    have ha := a.isLt
    have hb := b.isLt
    omega
  · intro q r _ _ s
    apply Fin.ext
    change ((s.val+q)%9+r)%9=((s.val+r)%9+q)%9
    omega

theorem weighted9_run (s : Fin 9) (xs : List Nat) :
    (weighted9Group.run s xs).val=(s.val+xs.sum)%9 := by
  induction xs generalizing s with
  | nil =>
    simp only [DFA.run_nil,List.sum_nil,Nat.add_zero]
    exact (Nat.mod_eq_of_lt s.isLt).symm
  | cons q xs ih =>
    rw [DFA.run_cons,ih]
    change (((s.val+q)%9)+xs.sum)%9=(s.val+(q+xs.sum))%9
    omega

/-- Concrete obstruction to independent generation of source and
    target action states by ANY returning original paired cycle:
    a finite abelian digit-sum observer cannot reach (0,1) from (0,0). -/
theorem exact_cycle_weighted9_obstruction (R : DFA N) (S : DFA K)
    {a : MixedNode N K} {xs ys : List Nat} (h : ExactPairedSegment R S a a xs ys) :
    ¬ (weighted9Group.run weighted9Group.start xs=0 ∧
       weighted9Group.run weighted9Group.start ys=1) := by
  intro hc
  have hm := (exact_cycle_mod9 R S h).2
  have hx := weighted9_run weighted9Group.start xs
  have hy := weighted9_run weighted9Group.start ys
  rw [hc.1] at hx
  rw [hc.2] at hy
  change 0=(0+xs.sum)%9 at hx
  change 1=(0+ys.sum)%9 at hy
  omega
#print axioms pairedMod9Potential
#print axioms pairedMod9Gate
#print axioms paired_mod9_gate00
#print axioms paired_mod9_gate05
#print axioms paired_mod9_gate10
#print axioms paired_mod9_gate15
#print axioms paired_mod9_gate20
#print axioms paired_mod9_gate25
#print axioms paired_mod9_gate30
#print axioms paired_mod9_gate35
#print axioms paired_mod9_gate40
#print axioms paired_mod9_gate_all
#print axioms paired_mod9_arc
#print axioms ExactPairedSegment
#print axioms exact_segment_extend
#print axioms exact_segment_append
#print axioms exact_segment_alphabet
#print axioms pair_sum_append
#print axioms exact_segment_mod9
#print axioms exact_cycle_mod9
#print axioms weighted9Group
#print axioms weighted9_abelian
#print axioms weighted9_run
#print axioms exact_cycle_weighted9_obstruction
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
