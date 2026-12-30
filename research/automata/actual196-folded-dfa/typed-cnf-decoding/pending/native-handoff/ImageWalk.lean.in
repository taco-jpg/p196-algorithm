import ImageBits
import ForwardPath

/-! Reconstruct an actual physical predecessor from every accepting mask
and conversely. The two INIT views are separated only by a real first row. -/

namespace Agent104.DFASafety.NativeCNF.Reverse
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open NativeVendor NativeEncodingCompleteness FinitePrefixCertificate
open Std.Sat
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Renewal
variable {N : Nat}

open Fusion196.Forward

private theorem round_trip :
    ∀ i ∈ List.range 45, ∀ s ∈ sourceViews i, code s = i := by decide +kernel

private theorem source_view : ∀ s ∈ Table.states, s ∈ sourceViews (code s) := by
  decide +kernel

theorem finish_sound (M : DFA N) (i : Fin 45) (a : Fin N) (e c : Option Nat)
    (hf : finish M i a e c = true) :
    ∃ s ∈ sourceViews i.val, ∃ z, Terminal s z ∧ M.final a z = true ∧
      terminalExtra s z = e ∧ terminalCenter s z = c := by
  obtain ⟨z,_,hh⟩ := List.any_eq_true.mp hf
  obtain ⟨ha,hm⟩ := Bool.and_eq_true_iff.mp hh
  obtain ⟨r,hr,hc⟩ := List.any_eq_true.mp hm
  have eq : r.extra = e ∧ slotCenter r.slot = c := of_decide_eq_true hc
  obtain ⟨_,s,hs,ht,hx,hy⟩ :=
    native_finish_rows_sound i.val z.val i.isLt z.isLt r hr
  exact ⟨s,hs,_,ht,ha,hx.symm.trans eq.1,hy.symm.trans eq.2⟩

theorem finish_complete (M : DFA N) (i : Fin 45) (a : Fin N) (s : State)
    (hs : s ∈ sourceViews i.val) (c : Option Nat) (ht : Terminal s c)
    (ha : M.final a c = true) :
    finish M i a (terminalExtra s c) (terminalCenter s c) = true := by
  let t : Table.TerminalRow := ⟨s,c,terminalExtra s c,terminalCenter s c⟩
  have hm : t ∈ Table.terminals := (Table.terminal_mem_iff _ _ _ _).mpr
    ⟨native_views_mem _ i.isLt s hs,ht,rfl,rfl⟩
  have hi := round_trip i.val (List.mem_range.mpr i.isLt) s hs
  have hc : CenterValid c := terminal_input_valid t hm
  have hr := every_terminal t hm
  change FinishRow.mk (terminalExtra s c) (centerCode (terminalCenter s c)) ∈
    finishRows (code s) (centerCode c) at hr
  rw [hi] at hr
  refine List.any_eq_true.mpr ⟨⟨centerCode c,centerCode_lt c hc⟩,inRange _,
    Bool.and_eq_true_iff.mpr ⟨?_,List.any_eq_true.mpr ⟨_,hr,?_⟩⟩⟩
  · change M.final a (slotCenter (centerCode c)) = true
    rwa [slot_code c hc]
  · exact decide_eq_true ⟨rfl,slot_code _ (terminal_output_valid t hm)⟩

theorem walk_complete {s : State} {u v : Word} (h : Walk s u v)
    (M : DFA N) (i : Fin 45) (a : Fin N)
    (hs : s ∈ sourceViews i.val) (ha : M.final (M.run a u.pairs) u.center = true) :
    Tail M (.row i a) v.pairs v.center := by
  induction h generalizing i a with
  | stop s c ht =>
    have hf := finish_complete M i a s hs c ht ha
    change Tail M (.row i a) (terminalExtra s c).toList (terminalCenter s c)
    cases he : terminalExtra s c with
    | none =>
      rw [he] at hf
      exact hf
    | some o =>
      let t : Table.TerminalRow := ⟨s,c,terminalExtra s c,terminalCenter s c⟩
      have hm : t ∈ Table.terminals := (Table.terminal_mem_iff _ _ _ _).mpr
        ⟨native_views_mem _ i.isLt s hs,ht,rfl,rfl⟩
      have hz : terminalCenter s c = none := terminal_extra_center_none t hm (by
        change terminalExtra s c ≠ none
        simp [he])
      rw [he,hz] at hf
      rw [hz]
      exact ⟨.extra,hf,rfl⟩
  | more s t x u v ht _ ih =>
    let e : Table.Edge := ⟨s,x,emit s x t.high,t⟩
    have hm : e ∈ Table.edges := (Table.edge_mem_iff _ _ _ _).mpr
      ⟨native_views_mem _ i.isLt s hs,ht,rfl⟩
    have hs' : t ∈ Table.states := (Table.edge_sound e hm).2.1
    have hi := round_trip i.val (List.mem_range.mpr i.isLt) s hs
    have hr := every_edge e hm
    change (code t,emit s x t.high) ∈ stepRows (code s) x at hr
    rw [hi] at hr
    let j : Fin 45 := ⟨code t,state_bound t hs'⟩
    refine ⟨.row j (M.step a x),?_,ih j (M.step a x) (source_view t hs') ha⟩
    exact List.any_eq_true.mpr ⟨⟨x,edge_input_lt e hm⟩,inRange _,decide_eq_true ⟨rfl,hr⟩⟩

def Possible (M : DFA N) (i : Fin 45) (a : Fin N) (v : Word) : Prop :=
  (i.val = 0 ∧ v = ⟨[7],some 18⟩) ∨
    ∃ s ∈ sourceViews i.val, ∃ u, Walk s u v ∧ M.final (M.run a u.pairs) u.center = true

theorem walk_sound (M : DFA N) (i : Fin 45) (a : Fin N) (xs : List Nat) (c : Option Nat)
    (h : Tail M (.row i a) xs c) : Possible M i a ⟨xs,c⟩ := by
  induction xs generalizing i a with
  | nil =>
    obtain ⟨s,hs,z,ht,ha,he,hc⟩ := finish_sound M i a none c h
    refine Or.inr ⟨s,hs,⟨[],z⟩,?_,ha⟩
    simpa only [he,hc,Option.toList_none] using Walk.stop s z ht
  | cons o os ih =>
    obtain ⟨u,hm,hr⟩ := h
    cases u with
    | seven =>
      obtain ⟨hi,ho⟩ : i.val = 0 ∧ o = 7 := of_decide_eq_true hm
      cases os with
      | nil =>
        have hc : c = some 18 := of_decide_eq_true hr
        exact Or.inl ⟨hi,by rw [ho,hc]⟩
      | cons _ _ => simp [Tail,move] at hr
    | extra =>
      cases os with
      | nil =>
        have hc : c = none := of_decide_eq_true hr
        obtain ⟨s,hs,z,ht,ha,he,hec⟩ := finish_sound M i a (some o) none hm
        refine Or.inr ⟨s,hs,⟨[],z⟩,?_,ha⟩
        simpa only [he,hec,hc,Option.toList_some] using Walk.stop s z ht
      | cons _ _ => simp [Tail,move] at hr
    | row j b =>
      obtain ⟨q,_,he⟩ := List.any_eq_true.mp hm
      obtain ⟨hd,hrow⟩ : M.step a q.val = b ∧ (j.val,o) ∈ stepRows i.val q.val :=
        of_decide_eq_true he
      obtain ⟨hbound,s,hs,ht,ho⟩ :=
        native_step_rows_sound i.val q.val i.isLt q.isLt (j.val,o) hrow
      have hj : j.val ≠ 0 := Nat.ne_of_gt hbound.1
      rcases ih j b hr with hh | ⟨t,htv,w,hw,ha⟩
      · exact False.elim (hj hh.1)
      · simp only [sourceViews,if_neg hj,List.mem_singleton] at htv
        subst t
        refine Or.inr ⟨s,hs,push q.val w,?_,?_⟩
        · change o = emit s q.val (regularView j.val).high at ho
          rw [ho]
          exact Walk.more _ _ _ _ ⟨os,c⟩ ht hw
        · change M.final (M.run (M.step a q.val) w.pairs) w.center = true
          rwa [hd]

theorem exact_image (M : DFA N) (v : Word) :
    (image M).accepts v ↔
      v = ⟨[7],some 18⟩ ∨ ∃ u, M.accepts u ∧ Link u v := by
  rw [accepts_iff]
  constructor
  · intro h
    rcases walk_sound M 0 M.start v.pairs v.center h with hh | ⟨s,hs,u,hw,ha⟩
    · exact Or.inl hh.2
    refine Or.inr ⟨u,ha,(link_iff _ _).mpr ?_⟩
    change s ∈ [initial 0,initial 1] at hs
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hs
    rcases hs with rfl | rfl
    · exact ⟨0,by decide,hw⟩
    · exact ⟨1,by decide,hw⟩
  · rintro (rfl|⟨u,ha,hl⟩)
    · exact ⟨.seven,rfl,rfl⟩
    obtain ⟨h,hh,hw⟩ := (link_iff _ _).mp hl
    refine walk_complete hw M 0 M.start ?_ ha
    change initial h ∈ [initial 0,initial 1]
    have : h = 0 ∨ h = 1 := by omega
    rcases this with rfl|rfl <;> simp

end Renewal

end Agent104.DFASafety.NativeCNF.Reverse
#print axioms Agent104.DFASafety.NativeCNF.Reverse.Renewal.finish_sound
#print axioms Agent104.DFASafety.NativeCNF.Reverse.Renewal.finish_complete
#print axioms Agent104.DFASafety.NativeCNF.Reverse.Renewal.walk_complete
#print axioms Agent104.DFASafety.NativeCNF.Reverse.Renewal.walk_sound
#print axioms Agent104.DFASafety.NativeCNF.Reverse.Renewal.exact_image
