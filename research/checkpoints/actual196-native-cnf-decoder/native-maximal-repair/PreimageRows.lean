import ProductCounter
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open NativeVendor NativeEncodingCompleteness FinitePrefixCertificate Fusion196.Forward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace Preimage
variable {K : Nat}
abbrev PreCell (K : Nat) := Fin 45 × Fin K
def init (P : DFA K) : PreCell K := (0,P.start)
def fromRow (P : DFA K) (b : Fin K) (r : Nat × Nat) : Option (PreCell K) :=
  if h : r.1 < 45 then some (⟨r.1,h⟩,P.step b r.2) else none
def preMove (P : DFA K) (a : PreCell K) (q : Nat) : List (PreCell K) :=
  if q < 19 then (stepRows a.1.val q).filterMap (fromRow P a.2) else []
def preFinal (P : DFA K) (a : PreCell K) (c : Option Nat) : Bool :=
  if CenterValid c then
    (finishRows a.1.val (centerCode c)).any fun r =>
      !(P.final (P.run a.2 r.extra.toList) (slotCenter r.slot))
  else false
def PreTail (P : DFA K) : PreCell K → List Nat → Option Nat → Prop
  | a,[],c => preFinal P a c = true
  | a,q::qs,c => ∃ b ∈ preMove P a q, PreTail P b qs c
private theorem round_trip :
    ∀ i ∈ List.range 45, ∀ s ∈ sourceViews i, code s = i := by decide +kernel
private theorem source_view : ∀ s ∈ Table.states, s ∈ sourceViews (code s) := by decide +kernel
theorem preFinal_sound (P : DFA K) (a : PreCell K) (c : Option Nat)
    (h : preFinal P a c = true) :
    ∃ s ∈ sourceViews a.1.val, Terminal s c ∧
      P.final (P.run a.2 (terminalExtra s c).toList) (terminalCenter s c) = false := by
  unfold preFinal at h
  split at h
  next hc =>
    obtain ⟨r,hr,he⟩ := List.any_eq_true.mp h
    obtain ⟨_,s,hs,ht,hex,hc'⟩ := native_finish_rows_sound a.1.val (centerCode c)
      a.1.isLt (centerCode_lt c hc) r hr
    rw [slot_code c hc] at ht hex hc'
    refine ⟨s,hs,ht,?_⟩
    rw [←hex,←hc']
    simpa using he
  next _ => contradiction
theorem preFinal_complete (P : DFA K) (a : PreCell K) (c : Option Nat) (s : State)
    (hs : s ∈ sourceViews a.1.val) (ht : Terminal s c)
    (hf : P.final (P.run a.2 (terminalExtra s c).toList) (terminalCenter s c) = false) :
    preFinal P a c = true := by
  let t : Table.TerminalRow := ⟨s,c,terminalExtra s c,terminalCenter s c⟩
  have hm : t ∈ Table.terminals := (Table.terminal_mem_iff _ _ _ _).mpr
    ⟨native_views_mem _ a.1.isLt s hs,ht,rfl,rfl⟩
  have hi := round_trip a.1.val (List.mem_range.mpr a.1.isLt) s hs
  have hc : CenterValid c := terminal_input_valid t hm
  have hr := every_terminal t hm
  change FinishRow.mk (terminalExtra s c) (centerCode (terminalCenter s c)) ∈
    finishRows (code s) (centerCode c) at hr
  rw [hi] at hr
  unfold preFinal
  rw [if_pos hc]
  apply List.any_eq_true.mpr
  refine ⟨_,hr,?_⟩
  change (!(P.final (P.run a.2 (terminalExtra s c).toList)
    (slotCenter (centerCode (terminalCenter s c))))) = true
  rw [slot_code _ (terminal_output_valid t hm),hf]
  rfl
theorem preMove_sound (P : DFA K) (a b : PreCell K) (q : Nat) (h : b ∈ preMove P a q) :
    a.1.val < 45 ∧ b.1.val ≠ 0 ∧ ∃ s ∈ sourceViews a.1.val,
      Transition s q (regularView b.1.val) ∧ b.2 = P.step a.2 (emit s q (regularView b.1.val).high) := by
  unfold preMove at h
  split at h
  next hq =>
    obtain ⟨r,hr,he⟩ := List.mem_filterMap.mp h
    unfold fromRow at he
    split at he
    next hj =>
      simp only [Option.some.injEq] at he
      subst b
      obtain ⟨hbound,s,hs,ht,ho⟩ := native_step_rows_sound a.1.val q a.1.isLt hq r hr
      exact ⟨a.1.isLt,Nat.ne_of_gt hbound.1,s,hs,ht,congrArg (P.step a.2) ho⟩
    next _ => contradiction
  next _ => simp at h
theorem preMove_complete (P : DFA K) (a : PreCell K) (s t : State) (q : Nat)
    (hs : s ∈ sourceViews a.1.val) (ht : Transition s q t) :
    ∃ b ∈ preMove P a q, t ∈ sourceViews b.1.val ∧ b.2 = P.step a.2 (emit s q t.high) := by
  let e : Table.Edge := ⟨s,q,emit s q t.high,t⟩
  have hm : e ∈ Table.edges := (Table.edge_mem_iff _ _ _ _).mpr
    ⟨native_views_mem _ a.1.isLt s hs,ht,rfl⟩
  have hs' : t ∈ Table.states := (Table.edge_sound e hm).2.1
  have hi := round_trip a.1.val (List.mem_range.mpr a.1.isLt) s hs
  have hr := every_edge e hm
  change (code t,emit s q t.high) ∈ stepRows (code s) q at hr
  rw [hi] at hr
  refine ⟨(⟨code t,state_bound t hs'⟩,P.step a.2 (emit s q t.high)),?_,source_view t hs',rfl⟩
  unfold preMove
  rw [if_pos (edge_input_lt e hm)]
  exact List.mem_filterMap.mpr ⟨_,hr,by simp [fromRow,state_bound t hs']⟩
theorem preTail_sound (P : DFA K) (a : PreCell K) (xs : List Nat) (c : Option Nat)
    (h : PreTail P a xs c) :
    ∃ s ∈ sourceViews a.1.val, ∃ v, Walk s ⟨xs,c⟩ v ∧
      P.final (P.run a.2 v.pairs) v.center = false := by
  induction xs generalizing a with
  | nil =>
    obtain ⟨s,hs,ht,hf⟩ := preFinal_sound P a c h
    exact ⟨s,hs,_,Walk.stop s c ht,hf⟩
  | cons q qs ih =>
    obtain ⟨b,hb,hr⟩ := h
    obtain ⟨_,hb0,s,hs,ht,he⟩ := preMove_sound P a b q hb
    obtain ⟨t,htv,v,hw,hf⟩ := ih b hr
    simp only [sourceViews,if_neg hb0,List.mem_singleton] at htv
    subst t
    refine ⟨s,hs,push (emit s q (regularView b.1.val).high) v,Walk.more _ _ _ _ _ ht hw,?_⟩
    change P.final (P.run (P.step a.2 (emit s q (regularView b.1.val).high)) v.pairs) v.center = false
    rwa [←he]
theorem preTail_complete (P : DFA K) (s : State) (u v : Word) (h : Walk s u v)
    (a : PreCell K) (hs : s ∈ sourceViews a.1.val)
    (hf : P.final (P.run a.2 v.pairs) v.center = false) : PreTail P a u.pairs u.center := by
  induction h generalizing a with
  | stop s c ht => exact preFinal_complete P a c s hs ht hf
  | more s t q u v ht _ ih =>
    obtain ⟨b,hb,hs',he⟩ := preMove_complete P a s t q hs ht
    refine ⟨b,hb,ih b hs' ?_⟩
    rw [he]
    exact hf
theorem preTail_init_iff (P : DFA K) (u : Word) :
    PreTail P (init P) u.pairs u.center ↔ ∃ v, Link u v ∧ ¬ P.accepts v := by
  constructor
  · intro h
    obtain ⟨s,hs,v,hw,hf⟩ := preTail_sound P (init P) u.pairs u.center h
    refine ⟨v,(link_iff _ _).2 ?_,fun ha => Bool.false_ne_true (hf.symm.trans ha)⟩
    change s ∈ [initial 0,initial 1] at hs
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hs
    rcases hs with rfl|rfl
    · exact ⟨0,by decide,hw⟩
    · exact ⟨1,by decide,hw⟩
  · rintro ⟨v,hl,hn⟩
    obtain ⟨h,hh,hw⟩ := (link_iff _ _).1 hl
    apply preTail_complete P _ _ _ hw (init P)
    · change initial h ∈ [initial 0,initial 1]
      have he : h = 0 ∨ h = 1 := by omega
      rcases he with rfl|rfl <;> simp
    · cases hf : P.final (P.run P.start v.pairs) v.center with
      | false => exact hf
      | true => exact False.elim (hn hf)
#print axioms preFinal_sound
#print axioms preFinal_complete
#print axioms preMove_sound
#print axioms preMove_complete
#print axioms preTail_sound
#print axioms preTail_complete
#print axioms preTail_init_iff
end Preimage
end Agent104.DFASafety.NativeCNF.Reverse.Renewal
