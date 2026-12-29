import Depth3CompactResult
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.TerminalGraph
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open NativeVendor NativeEncodingCompleteness Fusion196.Forward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
variable {N : Nat}

/-- Exact chronological joint path with both emitted coefficient lists. -/
inductive Trace (S : DFA N) : JointCell N → List Nat → List Nat → Prop where
  | start : Trace S (origin S) [] []
  | more {a b : JointCell N} {xs ys : List Nat} {q o : Nat}
      (h : Trace S a xs ys) (hq : q < 19)
      (he : (b.1.val,o) ∈ stepRows a.1.val q)
      (hin : S.step a.2.1 q = b.2.1) (hout : S.step a.2.2 o = b.2.2) :
      Trace S b (xs++[q]) (ys++[o])

theorem trace_of_reach (S : DFA N) (a : JointCell N) (h : Reach S a) :
    ∃ xs ys, Trace S a xs ys := by
  induction h with
  | start => exact ⟨[],[],Trace.start⟩
  | @more a b _ he ih =>
    obtain ⟨xs,ys,ht⟩ := ih
    obtain ⟨q,hq,⟨j,o⟩,hr,hj,hin,hout⟩ := (succ_iff S a b).1 (of_decide_eq_true he)
    dsimp at hj hout
    subst j
    exact ⟨xs++[q],ys++[o],Trace.more ht hq hr hin hout⟩

theorem trace_len (S : DFA N) {a : JointCell N} {xs ys : List Nat}
    (h : Trace S a xs ys) : xs.length = ys.length := by
  induction h with
  | start => rfl
  | more _ _ _ _ _ ih => simp [ih]

theorem trace_states (S : DFA N) {a : JointCell N} {xs ys : List Nat}
    (h : Trace S a xs ys) :
    S.run S.start xs = a.2.1 ∧ S.run S.start ys = a.2.2 := by
  induction h with
  | start => exact ⟨rfl,rfl⟩
  | more _ _ _ hin hout ih =>
    rw [DFA.run_append,DFA.run_append,ih.1,ih.2]
    exact ⟨hin,hout⟩

/-- Backfill a terminal Walk through the exact chronological row path,
    respecting the special initial row with both possible high carries. -/
theorem trace_backfill (S : DFA N) {a : JointCell N} {xs ys : List Nat}
    (h : Trace S a xs ys) (s : State) (hs : s ∈ sourceViews a.1.val) (u v : Word)
    (hw : Walk s u v) :
    ∃ k, k≤1 ∧ Walk (initial k) ⟨xs++u.pairs,u.center⟩ ⟨ys++v.pairs,v.center⟩ := by
  induction h generalizing s u v with
  | start =>
    change s ∈ [initial 0,initial 1] at hs
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hs
    rcases hs with rfl|rfl
    · exact ⟨0,by decide,by cases u; cases v; exact hw⟩
    · exact ⟨1,by decide,by cases u; cases v; exact hw⟩
  | @more a b xs ys q o h hq he hin hout ih =>
    obtain ⟨hb,s',hs',ht,ho⟩ := native_step_rows_sound a.1.val q a.1.isLt hq (b.1.val,o) he
    have hb0 : b.1.val ≠ 0 := Nat.ne_of_gt hb.1
    simp only [sourceViews,if_neg hb0,List.mem_singleton] at hs
    subst s
    have hw' := Walk.more s' (regularView b.1.val) q u v ht hw
    obtain ⟨k,hk,hp⟩ := ih s' hs' (push q u) (push (emit s' q (regularView b.1.val).high) v) hw'
    refine ⟨k,hk,?_⟩
    have ho' : o = emit s' q (regularView b.1.val).high := ho
    simpa only [push,List.append_assoc,List.singleton_append,←ho'] using hp

/-- Arbitrarily long chronological source traces, not necessarily a
    single chosen selfloop. This also covers nontrivial cycles. -/
def Cofinal (S : DFA N) (a : JointCell N) : Prop :=
  ∀ B : Nat, ∃ xs ys, B ≤ xs.length ∧ Trace S a xs ys

theorem cofinal_advance (S : DFA N) {a b : JointCell N} (h : Cofinal S a)
    (he : b ∈ succ S a) : Cofinal S b := by
  intro B
  obtain ⟨xs,ys,hB,ht⟩ := h B
  obtain ⟨q,hq,⟨j,o⟩,hr,hj,hin,hout⟩ := (succ_iff S a b).1 he
  dsimp at hj hout
  subst j
  exact ⟨xs++[q],ys++[o],by simp; omega,Trace.more ht hq hr hin hout⟩

/-- A finite cofinal-row certificate needs only reachable marked nodes
    and a marked predecessor for each one. The reverse induction gives
    paths of arbitrary length; no graph exhaustion or SCC oracle is used. -/
theorem cofinal_of_predecessor (S : DFA N) (P : JointCell N → Prop)
    (hreach : ∀ a, P a → Reach S a)
    (hpred : ∀ b, P b → ∃ a, P a ∧ b ∈ succ S a) :
    ∀ a, P a → Cofinal S a := by
  intro a ha B
  induction B generalizing a with
  | zero =>
    obtain ⟨xs,ys,h⟩ := trace_of_reach S a (hreach a ha)
    exact ⟨xs,ys,Nat.zero_le _,h⟩
  | succ B ih =>
    obtain ⟨p,hp,he⟩ := hpred a ha
    obtain ⟨xs,ys,hB,ht⟩ := ih p hp
    obtain ⟨q,hq,⟨j,o⟩,hr,hj,hin,hout⟩ := (succ_iff S p a).1 he
    dsimp at hj hout
    subst j
    exact ⟨xs++[q],ys++[o],by simp; omega,Trace.more ht hq hr hin hout⟩

def cellOf (S : DFA N) (w : Word) (hc : CenterValid w.center) : FinalCell N :=
  (S.run S.start w.pairs,⟨centerCode w.center,centerCode_lt _ hc⟩)

def CofinalLink (S : DFA N) (x y : FinalCell N) : Prop :=
  ∀ B : Nat, ∃ u v : Word, Link u v ∧ B≤u.pairs.length ∧ B≤v.pairs.length ∧
    S.run S.start u.pairs = x.1 ∧ u.center = slotCenter x.2.val ∧
    S.run S.start v.pairs = y.1 ∧ v.center = slotCenter y.2.val

theorem cofinal_terminal (S : DFA N) (a : JointCell N) (hc : Cofinal S a)
    (z : Fin 11) (r : FinishRow) (hr : r ∈ finishRows a.1.val z.val)
    (hs : r.slot < 11) :
    CofinalLink S (a.2.1,z) (S.run a.2.2 r.extra.toList,⟨r.slot,hs⟩) := by
  intro B
  obtain ⟨xs,ys,hB,htr⟩ := hc B
  obtain ⟨_,s,hsv,ht,hExtra,hCenter⟩ :=
    native_finish_rows_sound a.1.val z.val a.1.isLt z.isLt r hr
  let u : Word := ⟨xs,slotCenter z.val⟩
  let v : Word := ⟨ys++r.extra.toList,slotCenter r.slot⟩
  have hwalk := Walk.stop s (slotCenter z.val) ht
  obtain ⟨k,hk,hw⟩ := trace_backfill S htr s hsv _ _ hwalk
  have hw' : Walk (initial k) u v := by
    dsimp [u,v]
    simpa only [List.append_nil,hExtra,hCenter] using hw
  have hstate := trace_states S htr
  have hlen := trace_len S htr
  refine ⟨u,v,(link_iff _ _).2 ⟨k,hk,hw'⟩,hB,?_,hstate.1,rfl,?_,rfl⟩
  · simp [v,←hlen]
    omega
  · change S.run S.start (ys++r.extra.toList) = S.run a.2.2 r.extra.toList
    rw [DFA.run_append,hstate.2]

#print axioms trace_of_reach
#print axioms trace_len
#print axioms trace_states
#print axioms trace_backfill
#print axioms cofinal_advance
#print axioms cofinal_of_predecessor
#print axioms cofinal_terminal
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.TerminalGraph
