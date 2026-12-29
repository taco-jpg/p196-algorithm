import PairwiseExact
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open NativeVendor NativeEncodingCompleteness Fusion196.Forward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- Generic finite-row observer; only the physical row table determines the
    preimage transition, independently of every final head predicate. -/
structure HeadObs (A : Type) where
  start : A
  step : A → Nat → A
  finish : A → Option Nat → List (Option Nat)

def obsRun {A : Type} (O : HeadObs A) (a : A) (xs : List Nat) : A :=
  xs.foldl O.step a

def obsHead (a : Option Nat) (q : Nat) : Option Nat :=
  match a with
  | none => some q
  | some _ => a

def headObs : HeadObs (Option Nat) where
  start := none
  step := obsHead
  finish a _ := [a]

def rowMove {A : Type} (O : HeadObs A) (a : Nat × A) (q : Nat) : List (Nat × A) :=
  if q < 19 then (stepRows a.1 q).map (fun r => (r.1,O.step a.2 r.2)) else []

def rowFinish {A : Type} (O : HeadObs A) (a : Nat × A) (c : Option Nat) : List (Option Nat) :=
  if CenterValid c then (finishRows a.1 (centerCode c)).flatMap (fun r =>
    O.finish (obsRun O a.2 r.extra.toList) (slotCenter r.slot)) else []

def preObs {A : Type} (O : HeadObs A) : HeadObs (List (Nat × A)) where
  start := [(0,O.start)]
  step S q := S.flatMap (fun a => rowMove O a q)
  finish S c := S.flatMap (fun a => rowFinish O a c)

def obs1 := preObs headObs
def obs2 := preObs obs1

def seen {A : Type} (O : HeadObs A) (xs : List Nat) := obsRun O O.start xs

theorem head_sink (x : Nat) (xs : List Nat) : obsRun headObs (some x) xs = some x := by
  induction xs with
  | nil => rfl
  | cons q qs ih => exact ih

theorem head_exact (w : Word) : headObs.finish (seen headObs w.pairs) w.center = [w.pairs.head?] := by
  rcases w with ⟨xs,c⟩
  cases xs with
  | nil => rfl
  | cons q qs =>
    change [obsRun headObs (some q) qs] = [some q]
    rw [head_sink]

theorem row_move_sound {A : Type} (O : HeadObs A) (a b : Nat × A) (q : Nat)
    (ha : a.1 < 45) (h : b ∈ rowMove O a q) :
    b.1 < 45 ∧ b.1 ≠ 0 ∧ ∃ s ∈ sourceViews a.1,
      Transition s q (regularView b.1) ∧ b.2 = O.step a.2 (emit s q (regularView b.1).high) := by
  unfold rowMove at h
  split at h
  next hq =>
    obtain ⟨r,hr,he⟩ := List.mem_map.mp h
    subst b
    obtain ⟨hb,s,hs,ht,ho⟩ := native_step_rows_sound a.1 q ha hq r hr
    exact ⟨hb.2,Nat.ne_of_gt hb.1,s,hs,ht,congrArg (O.step a.2) ho⟩
  next _ => simp at h

theorem row_move_complete {A : Type} (O : HeadObs A) (a : Nat × A) (s t : State) (q : Nat)
    (ha : a.1 < 45) (hs : s ∈ sourceViews a.1) (ht : Transition s q t) :
    ∃ b ∈ rowMove O a q, b.1 < 45 ∧ t ∈ sourceViews b.1 ∧ b.2 = O.step a.2 (emit s q t.high) := by
  let e : Table.Edge := ⟨s,q,emit s q t.high,t⟩
  have hm : e ∈ Table.edges := (Table.edge_mem_iff _ _ _ _).mpr
    ⟨native_views_mem _ ha s hs,ht,rfl⟩
  have hc : code s = a.1 := by
    have hrt : ∀ i ∈ List.range 45, ∀ s ∈ sourceViews i, code s = i := by decide +kernel
    exact hrt _ (List.mem_range.mpr ha) _ hs
  have hr := every_edge e hm
  change (code t,emit s q t.high) ∈ stepRows (code s) q at hr
  rw [hc] at hr
  have htmem := (Table.edge_sound e hm).2.1
  refine ⟨(code t,O.step a.2 (emit s q t.high)),?_,state_bound t htmem,?_,rfl⟩
  · rw [rowMove,if_pos (edge_input_lt e hm)]
    exact List.mem_map.mpr ⟨_,hr,rfl⟩
  · have hv : ∀ z ∈ Table.states, z ∈ sourceViews (code z) := by decide +kernel
    exact hv t htmem

theorem row_finish_sound {A : Type} (O : HeadObs A) (a : Nat × A) (c h : Option Nat)
    (ha : a.1 < 45) (hh : h ∈ rowFinish O a c) :
    ∃ s ∈ sourceViews a.1, Terminal s c ∧
      h ∈ O.finish (obsRun O a.2 (terminalExtra s c).toList) (terminalCenter s c) := by
  unfold rowFinish at hh
  split at hh
  next hc =>
    obtain ⟨r,hr,he⟩ := List.mem_flatMap.mp hh
    obtain ⟨_,s,hs,ht,hex,hc'⟩ := native_finish_rows_sound a.1 (centerCode c)
      ha (centerCode_lt c hc) r hr
    rw [slot_code c hc] at ht hex hc'
    exact ⟨s,hs,ht,by rw [←hex,←hc']; exact he⟩
  next _ => simp at hh

theorem row_finish_complete {A : Type} (O : HeadObs A) (a : Nat × A) (c h : Option Nat) (s : State)
    (ha : a.1 < 45) (hs : s ∈ sourceViews a.1) (ht : Terminal s c)
    (hf : h ∈ O.finish (obsRun O a.2 (terminalExtra s c).toList) (terminalCenter s c)) :
    h ∈ rowFinish O a c := by
  let t : Table.TerminalRow := ⟨s,c,terminalExtra s c,terminalCenter s c⟩
  have hm : t ∈ Table.terminals := (Table.terminal_mem_iff _ _ _ _).mpr
    ⟨native_views_mem _ ha s hs,ht,rfl,rfl⟩
  have hc : CenterValid c := terminal_input_valid t hm
  have hr := every_terminal t hm
  have hrt : ∀ i ∈ List.range 45, ∀ s ∈ sourceViews i, code s = i := by decide +kernel
  change FinishRow.mk (terminalExtra s c) (centerCode (terminalCenter s c)) ∈
    finishRows (code s) (centerCode c) at hr
  rw [hrt _ (List.mem_range.mpr ha) _ hs] at hr
  unfold rowFinish
  rw [if_pos hc]
  apply List.mem_flatMap.mpr
  refine ⟨_,hr,?_⟩
  change h ∈ O.finish (obsRun O a.2 (terminalExtra s c).toList)
    (slotCenter (centerCode (terminalCenter s c)))
  rw [slot_code _ (terminal_output_valid t hm)]
  exact hf

def obsTail {A : Type} (O : HeadObs A) (a : Nat × A) : List Nat → Option Nat → Option Nat → Prop
  | [],c,h => h ∈ rowFinish O a c
  | q::qs,c,h => ∃ b ∈ rowMove O a q, obsTail O b qs c h

theorem obs_tail_sound {A : Type} (O : HeadObs A) (a : Nat × A) (xs : List Nat) (c h : Option Nat)
    (ha : a.1 < 45) (ht : obsTail O a xs c h) :
    ∃ s ∈ sourceViews a.1, ∃ v, Walk s ⟨xs,c⟩ v ∧ h ∈ O.finish (obsRun O a.2 v.pairs) v.center := by
  induction xs generalizing a with
  | nil =>
    obtain ⟨s,hs,ht',hf⟩ := row_finish_sound O a c h ha ht
    exact ⟨s,hs,_,Walk.stop s c ht',hf⟩
  | cons q qs ih =>
    obtain ⟨b,hb,hr⟩ := ht
    obtain ⟨hb',hb0,s,hs,he,hh⟩ := row_move_sound O a b q ha hb
    obtain ⟨t,htv,v,hw,hf⟩ := ih b hb' hr
    simp only [sourceViews,if_neg hb0,List.mem_singleton] at htv
    subst t
    refine ⟨s,hs,push (emit s q (regularView b.1).high) v,Walk.more _ _ _ _ _ he hw,?_⟩
    change h ∈ O.finish (obsRun O (O.step a.2 (emit s q (regularView b.1).high)) v.pairs) v.center
    rwa [←hh]

theorem obs_tail_complete {A : Type} (O : HeadObs A) (s : State) (u v : Word) (hw : Walk s u v)
    (a : Nat × A) (ha : a.1 < 45) (hs : s ∈ sourceViews a.1)
    (h : Option Nat) (hf : h ∈ O.finish (obsRun O a.2 v.pairs) v.center) : obsTail O a u.pairs u.center h := by
  induction hw generalizing a with
  | stop s c ht => exact row_finish_complete O a c h s ha hs ht hf
  | more s t q u v ht _ ih =>
    obtain ⟨b,hb,hb',hs',he⟩ := row_move_complete O a s t q ha hs ht
    refine ⟨b,hb,ih b hb' hs' ?_⟩
    rw [he]
    exact hf

theorem pre_eval {A : Type} (O : HeadObs A) (S : List (Nat × A)) (xs : List Nat) (c h : Option Nat) :
    h ∈ (preObs O).finish (obsRun (preObs O) S xs) c ↔ ∃ a ∈ S, obsTail O a xs c h := by
  induction xs generalizing S with
  | nil => simp [obsRun,preObs,obsTail]
  | cons q qs ih =>
    change h ∈ (preObs O).finish (obsRun (preObs O) (S.flatMap fun a => rowMove O a q) qs) c ↔ _
    rw [ih]
    simp only [List.mem_flatMap,obsTail]
    constructor
    · rintro ⟨b,⟨a,ha,hb⟩,ht⟩
      exact ⟨a,ha,b,hb,ht⟩
    · rintro ⟨a,ha,b,hb,ht⟩
      exact ⟨b,⟨a,ha,hb⟩,ht⟩

theorem pre_exact {A : Type} (O : HeadObs A) (w : Word) (h : Option Nat) :
    h ∈ (preObs O).finish (seen (preObs O) w.pairs) w.center ↔
    ∃ v, Link w v ∧ h ∈ O.finish (seen O v.pairs) v.center := by
  unfold seen
  rw [pre_eval]
  simp only [preObs,List.mem_singleton]
  constructor
  · rintro ⟨a,rfl,ht⟩
    obtain ⟨s,hs,v,hw,hf⟩ := obs_tail_sound O (0,O.start) w.pairs w.center h (by change 0 < 45; decide) ht
    refine ⟨v,(link_iff _ _).2 ?_,hf⟩
    change s ∈ [initial 0,initial 1] at hs
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hs
    rcases hs with rfl|rfl
    · exact ⟨0,by decide,hw⟩
    · exact ⟨1,by decide,hw⟩
  · rintro ⟨v,hl,hf⟩
    obtain ⟨k,hk,hw⟩ := (link_iff _ _).1 hl
    refine ⟨(0,O.start),rfl,obs_tail_complete O _ _ _ hw (0,O.start) (by change 0 < 45; decide) ?_ h hf⟩
    change initial k ∈ [initial 0,initial 1]
    have hk' : k=0 ∨ k=1 := by omega
    rcases hk' with rfl|rfl <;> simp

theorem first_head_exact (w : Word) (h : Option Nat) :
    h ∈ obs1.finish (seen obs1 w.pairs) w.center ↔ ∃ v, Link w v ∧ v.pairs.head? = h := by
  rw [show obs1 = preObs headObs from rfl,pre_exact]
  simp only [head_exact,List.mem_singleton]
  exact exists_congr (fun _ => and_congr Iff.rfl eq_comm)

theorem second_head_exact (w : Word) (h : Option Nat) :
    h ∈ obs2.finish (seen obs2 w.pairs) w.center ↔
      ∃ v z, Link w v ∧ Link v z ∧ z.pairs.head? = h := by
  rw [show obs2 = preObs obs1 from rfl,pre_exact]
  simp only [first_head_exact]
  constructor
  · rintro ⟨v,hv,z,hz,he⟩
    exact ⟨v,z,hv,hz,he⟩
  · rintro ⟨v,z,hv,hz,he⟩
    exact ⟨v,hv,z,hz,he⟩

#print axioms head_exact
#print axioms row_move_sound
#print axioms row_move_complete
#print axioms row_finish_sound
#print axioms row_finish_complete
#print axioms obs_tail_sound
#print axioms obs_tail_complete
#print axioms pre_eval
#print axioms pre_exact
#print axioms first_head_exact
#print axioms second_head_exact
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage
