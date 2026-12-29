import MixedProfileRank
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.TerminalGraph
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
variable {N K : Nat}

abbrev MixedNode (K N : Nat) := Fin 45 × Fin K × Fin N

def rowOnly : DFA 1 where
  positive := by decide
  step _ _ := 0
  final _ _ := true

def mixedOrigin (R : DFA K) (S : DFA N) : MixedNode K N := (0,R.start,S.start)

def MixedArc (R : DFA K) (S : DFA N) (a b : MixedNode K N) (q o : Nat) : Prop :=
  q<19 ∧ (b.1.val,o)∈stepRows a.1.val q ∧ R.step a.2.1 q=b.2.1 ∧ S.step a.2.2 o=b.2.2

/-- The row-only trace is independent of the two observers. We reuse the
    original physical backfill proof instead of inventing another arithmetic. -/
def MixedTrace (R : DFA K) (S : DFA N) (a : MixedNode K N) (xs ys : List Nat) : Prop :=
  Trace rowOnly (a.1,0,0) xs ys ∧ R.run R.start xs=a.2.1 ∧ S.run S.start ys=a.2.2

theorem mixed_trace_start (R : DFA K) (S : DFA N) : MixedTrace R S (mixedOrigin R S) [] [] :=
  ⟨Trace.start,rfl,rfl⟩

theorem mixed_trace_more (R : DFA K) (S : DFA N) {a b : MixedNode K N}
    {xs ys : List Nat} {q o : Nat} (h : MixedTrace R S a xs ys) (he : MixedArc R S a b q o) :
    MixedTrace R S b (xs++[q]) (ys++[o]) := by
  refine ⟨Trace.more h.1 he.1 he.2.1 rfl rfl,?_,?_⟩
  · rw [DFA.run_append,h.2.1]; exact he.2.2.1
  · rw [DFA.run_append,h.2.2]; exact he.2.2.2

def MixedReach (R : DFA K) (S : DFA N) (a : MixedNode K N) : Prop := ∃ xs ys, MixedTrace R S a xs ys

def MixedCofinal (R : DFA K) (S : DFA N) (a : MixedNode K N) : Prop :=
  ∀ B : Nat, ∃ xs ys, B≤xs.length ∧ MixedTrace R S a xs ys

theorem mixed_reach_start (R : DFA K) (S : DFA N) : MixedReach R S (mixedOrigin R S) :=
  ⟨[],[],mixed_trace_start R S⟩

theorem mixed_reach_more (R : DFA K) (S : DFA N) {a b : MixedNode K N} {q o : Nat}
    (h : MixedReach R S a) (he : MixedArc R S a b q o) : MixedReach R S b := by
  obtain ⟨xs,ys,ht⟩ := h
  exact ⟨_,_,mixed_trace_more R S ht he⟩

/-- Marked predecessor certificate on the ASYMMETRIC graph. -/
theorem mixed_cofinal_predecessors (R : DFA K) (S : DFA N) (P : MixedNode K N → Prop)
    (hr : ∀ a, P a → MixedReach R S a)
    (hp : ∀ b, P b → ∃ a q o, P a ∧ MixedArc R S a b q o) :
    ∀ a, P a → MixedCofinal R S a := by
  intro a ha B
  induction B generalizing a with
  | zero =>
    obtain ⟨xs,ys,ht⟩ := hr a ha
    exact ⟨xs,ys,Nat.zero_le _,ht⟩
  | succ B ih =>
    obtain ⟨p,q,o,hp',he⟩ := hp a ha
    obtain ⟨xs,ys,hB,ht⟩ := ih p hp'
    exact ⟨xs++[q],ys++[o],by simp; omega,mixed_trace_more R S ht he⟩

theorem mixed_cofinal_terminal (R : DFA K) (S : DFA N) (a : MixedNode K N)
    (hc : MixedCofinal R S a) (z : Fin 11) (r : FinishRow)
    (hr : r∈finishRows a.1.val z.val) (hs : r.slot<11) :
    CofinalBetween R S (a.2.1,z) (S.run a.2.2 r.extra.toList,⟨r.slot,hs⟩) := by
  intro B
  obtain ⟨xs,ys,hB,htr⟩ := hc B
  obtain ⟨_,s,hsv,ht,hExtra,hCenter⟩ := native_finish_rows_sound a.1.val z.val a.1.isLt z.isLt r hr
  let u : Word := ⟨xs,slotCenter z.val⟩
  let v : Word := ⟨ys++r.extra.toList,slotCenter r.slot⟩
  obtain ⟨k,hk,hw⟩ := trace_backfill rowOnly htr.1 s hsv _ _ (Walk.stop s (slotCenter z.val) ht)
  have hw' : Walk (initial k) u v := by
    dsimp [u,v]
    simpa only [List.append_nil,hExtra,hCenter] using hw
  have hlen := trace_len rowOnly htr.1
  refine ⟨u,v,(link_iff _ _).2 ⟨k,hk,hw'⟩,hB,?_,htr.2.1,rfl,?_,rfl⟩
  · simp [v,←hlen]; omega
  · change S.run S.start (ys++r.extra.toList) = S.run a.2.2 r.extra.toList
    rw [DFA.run_append,htr.2.2]

#print axioms mixed_trace_start
#print axioms mixed_trace_more
#print axioms mixed_reach_start
#print axioms mixed_reach_more
#print axioms mixed_cofinal_predecessors
#print axioms mixed_cofinal_terminal
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.TerminalGraph
