import HC28ActualEvenCofinal
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000
variable {J : Nat}

/-- Low final output beginning literally with 4. -/
def GC28Low (zs : List Nat) : Prop :=
  ∃ rs, zs=4::rs ∧ ∀ q∈zs, q<10

theorem gc28Low_append {zs : List Nat} (h : GC28Low zs) (v : Nat) (hv : v<10) :
    GC28Low (zs++[v]) := by
  obtain ⟨rs,rfl,hlo⟩ := h
  refine ⟨rs++[v],rfl,?_⟩
  intro q hq
  rcases List.mem_append.mp hq with h|h
  · exact hlo q h
  · have he := List.mem_singleton.mp h
    omega

theorem gc28Low_prefix (bs : List (Fin 4)) : GC28Low ([4,4,1,3]++gc28Out bs) := by
  refine ⟨[4,1,3]++gc28Out bs,rfl,?_⟩
  intro q hq
  simp only [List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with (rfl|rfl|rfl|rfl)|h <;> try decide
  exact gc28Out_low bs q h

/-- A second type of last-step alternative: same source input10,
    intermediate1 instead of2, final output1 lower. This reaches
    canonical synchronized carries (23,3) or (23,15). -/
def gc28LowCarry (b : Bool) : CrossCarry := if b then (23,15) else (23,3)
theorem gc28LowPre3 : ∀ b : Bool, CrossArc (34,24) (gc28LowCarry b) 10 1 2 := by
  unfold CrossArc MixedArc
  decide +kernel
theorem gc28LowLoop1 : ∀ (b : Bool) (i : Fin 4),
    CrossArc (gc28Port i) (gc28LowCarry b) 10 1 (2+2*i.val) := by
  unfold CrossArc MixedArc
  decide +kernel

theorem gc28LowAltBody_trace (b : Bool) (bs : List (Fin 4)) {xs ys zs : List Nat}
    (h : CrossTrace (34,16) xs ys zs) (hl : GC28Low zs)
    (halt : ∃ ya za, CrossTrace (gc28LowCarry b) xs ya za ∧ GC28Low za) :
    ∃ ya za, CrossTrace (gc28LowCarry b) (xs++gc28Body bs) ya za ∧ GC28Low za := by
  induction bs generalizing xs ys zs with
  | nil => simpa only [gc28Body,List.append_nil] using halt
  | cons i bs ih =>
    have t0 := cross_trace_more h (gc28loop0 i)
    have t1 := cross_trace_more t0 (gc28loop1 i)
    have t2 := cross_trace_more t0 (gc28LowLoop1 b i)
    have h3 : 3+2*i.val<10 := by have := i.isLt; omega
    have h2 : 2+2*i.val<10 := by have := i.isLt; omega
    have hl0 := gc28Low_append hl _ h3
    have hl1 := gc28Low_append hl0 _ h3
    have hl2 := gc28Low_append hl0 _ h2
    have hh := ih t1 hl1 ⟨_,_,t2,hl2⟩
    simpa only [gc28Body,List.append_assoc,List.cons_append,List.nil_append] using hh

theorem gc28LowAltPrefix_trace (b : Bool) (bs : List (Fin 4)) :
    ∃ ys zs, CrossTrace (gc28LowCarry b) (gc28Prefix bs) ys zs ∧ GC28Low zs := by
  have t0 := cross_trace_more cross_trace_start gc28pre0
  have t1 := cross_trace_more t0 gc28pre1
  have t2 := cross_trace_more t1 gc28pre2
  have t3 := cross_trace_more t2 gc28pre3
  have ta := cross_trace_more t2 (gc28LowPre3 b)
  have hl : GC28Low [4,4,1,3] := ⟨[4,1,3],rfl,by decide +kernel⟩
  have ha : GC28Low [4,4,1,2] := ⟨[4,1,2],rfl,by decide +kernel⟩
  have hh := gc28LowAltBody_trace b bs t3 hl ⟨_,_,ta,ha⟩
  simpa only [gc28Prefix,List.nil_append,List.append_assoc,List.cons_append] using hh

/-- Nine explicitly covered bare centers; the two omitted literal
    centers are 8 and 18. Omission is not claimed feasible/safe. -/
inductive GC28Bare
  | even | c0 | c2 | c4 | c6 | c10 | c12 | c14 | c16

def gc28BareSlot : GC28Bare → Fin 11
  | .even => 0
  | .c0 => 1
  | .c2 => 2
  | .c4 => 3
  | .c6 => 4
  | .c10 => 6
  | .c12 => 7
  | .c14 => 8
  | .c16 => 9

def gc28BareCarry : GC28Bare → CrossCarry
  | .even | .c10 | .c12 => (34,4)
  | .c14 | .c16 => (34,16)
  | .c0 | .c2 => (23,3)
  | .c4 | .c6 => (23,15)

def gc28BareMidSlot : GC28Bare → Fin 11
  | .even => 0
  | .c0 | .c10 => 2
  | .c2 | .c12 => 4
  | .c4 | .c14 => 6
  | .c6 | .c16 => 8

def gc28BareRow1 (k : GC28Bare) : FinishRow := ⟨none,(gc28BareMidSlot k).val⟩
def gc28BareRow2 : GC28Bare → FinishRow
  | .even => ⟨none,3⟩
  | .c0 => ⟨some 3,0⟩
  | .c2 => ⟨some 7,0⟩
  | .c4 => ⟨some 2,0⟩
  | .c6 => ⟨some 6,0⟩
  | .c10 => ⟨some 4,0⟩
  | .c12 => ⟨some 8,0⟩
  | .c14 => ⟨some 3,0⟩
  | .c16 => ⟨some 7,0⟩

theorem gc28Bare_finish1 (k : GC28Bare) :
    gc28BareRow1 k∈finishRows (gc28BareCarry k).1.val (gc28BareSlot k).val := by cases k <;> decide +kernel
theorem gc28Bare_finish2 (k : GC28Bare) :
    gc28BareRow2 k∈finishRows (gc28BareCarry k).2.val (gc28BareMidSlot k).val := by cases k <;> decide +kernel

theorem gc28Bare_trace (k : GC28Bare) (bs : List (Fin 4)) :
    ∃ ys zs, CrossTrace (gc28BareCarry k) (gc28Prefix bs) ys zs ∧ GC28Low zs := by
  cases k
  · exact ⟨_,_,gc28AltPrefix_trace bs,gc28Low_prefix bs⟩
  · exact gc28LowAltPrefix_trace false bs
  · exact gc28LowAltPrefix_trace false bs
  · exact gc28LowAltPrefix_trace true bs
  · exact gc28LowAltPrefix_trace true bs
  · exact ⟨_,_,gc28AltPrefix_trace bs,gc28Low_prefix bs⟩
  · exact ⟨_,_,gc28AltPrefix_trace bs,gc28Low_prefix bs⟩
  · exact ⟨_,_,gc28Prefix_trace bs,gc28Low_prefix bs⟩
  · exact ⟨_,_,gc28Prefix_trace bs,gc28Low_prefix bs⟩

/-- General exact two-step rejection for all nine covered bare
    centers and every arbitrary four-way block body. -/
theorem gc28Bare_rejected (M : DFA J) (hc : Closed M) (hsafe : Safe M)
    (hs : M.accepts ⟨[7],some 18⟩) (k : GC28Bare) (bs : List (Fin 4)) :
    ¬M.accepts ⟨gc28Prefix bs,slotCenter (gc28BareSlot k).val⟩ := by
  intro ha
  obtain ⟨ys,zs,ht,hlo⟩ := gc28Bare_trace k bs
  have hfirst := cross_literal_finish ht.1 (gc28BareSlot k) (gc28BareRow1 k) (gc28Bare_finish1 k)
  have hl1 : Link ⟨gc28Prefix bs,slotCenter (gc28BareSlot k).val⟩
      ⟨ys,slotCenter (gc28BareMidSlot k).val⟩ := by
    simpa only [gc28BareRow1,Option.toList,List.append_nil] using hfirst
  have hl2 := cross_literal_finish ht.2 (gc28BareMidSlot k) (gc28BareRow2 k) (gc28Bare_finish2 k)
  have hi := (image_inclusion M).2 ⟨hc,hs⟩
  have hb := hi _ ((exact_image M _).2 (Or.inr ⟨_,ha,hl1⟩))
  have hd := (exact_image M _).2 (Or.inr ⟨_,hb,hl2⟩)
  have hs' : Safe (image M) := fun L q hp hw => hsafe L q hp (hi _ hw)
  have hacc := (image_safe_iff M).1 hs' _ hd
  obtain ⟨rs,he,hlo'⟩ := hlo
  have hrun : safeMonitor.run safeMonitor.start (zs++(gc28BareRow2 k).extra.toList)=1 := by
    rw [he]
    change safeMonitor.run (safeMonitor.step safeMonitor.start 4)
      (rs++(gc28BareRow2 k).extra.toList)=1
    rw [show safeMonitor.step safeMonitor.start 4=1 by decide +kernel]
    apply gc28_low_run
    intro q hq
    rcases List.mem_append.mp hq with h|h
    · exact hlo' q (he ▸ List.mem_cons_of_mem _ h)
    · cases k <;> simp [gc28BareRow2] at h <;> omega
  change safeMonitor.final (safeMonitor.run safeMonitor.start (zs++(gc28BareRow2 k).extra.toList))
    (slotCenter (gc28BareRow2 k).slot)=true at hacc
  rw [hrun] at hacc
  cases k <;> exact Bool.false_ne_true hacc

/-- The actual original M's entire t28 four-block orbit can accept
    a legal terminal center ONLY if it is exactly 8 or 18. -/
theorem gc28BlockOrbit_center_only8or18 (M : DFA J) (hc : Closed M)
    (hsafe : Safe M) (hs : M.accepts ⟨[7],some 18⟩)
    {s : Fin J} (hm : gc28BlockOrbit M s) (z : Fin 11)
    (hf : M.final s (slotCenter z.val)=true) : z.val=5 ∨ z.val=10 := by
  obtain ⟨bs,he⟩ := hm
  have hcover : ∀ z : Fin 11, z.val=5 ∨ z.val=10 ∨
      z=gc28BareSlot .even ∨ z=gc28BareSlot .c0 ∨ z=gc28BareSlot .c2 ∨
      z=gc28BareSlot .c4 ∨ z=gc28BareSlot .c6 ∨ z=gc28BareSlot .c10 ∨
      z=gc28BareSlot .c12 ∨ z=gc28BareSlot .c14 ∨ z=gc28BareSlot .c16 := by decide +kernel
  have hbad : ∀ k : GC28Bare, z=gc28BareSlot k → False := by
    intro k hz
    apply gc28Bare_rejected M hc hsafe hs k bs
    change M.final (M.run M.start (gc28Prefix bs)) (slotCenter (gc28BareSlot k).val)=true
    rwa [he,←hz]
  rcases hcover z with h|h|h|h|h|h|h|h|h|h|h
  · exact Or.inl h
  · exact Or.inr h
  all_goals exact False.elim (hbad _ h)

#print axioms GC28Low
#print axioms gc28Low_append
#print axioms gc28Low_prefix
#print axioms gc28LowCarry
#print axioms gc28LowPre3
#print axioms gc28LowLoop1
#print axioms gc28LowAltBody_trace
#print axioms gc28LowAltPrefix_trace
#print axioms GC28Bare
#print axioms gc28BareSlot
#print axioms gc28BareCarry
#print axioms gc28BareMidSlot
#print axioms gc28BareRow1
#print axioms gc28BareRow2
#print axioms gc28Bare_finish1
#print axioms gc28Bare_finish2
#print axioms gc28Bare_trace
#print axioms gc28Bare_rejected
#print axioms gc28BlockOrbit_center_only8or18
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
