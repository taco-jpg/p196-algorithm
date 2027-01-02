import P196.OriginalCountObserver.FirstHit89QuietGapFamily

/-!
Exact original zero-stock inverse boundary.
The source classifies nonempty zero-output tails ending at true center zero.
The coefficient-nine overflow branch is retained. This is not an ancestry
cutoff, an unbounded-history construction, or a literal196 theorem.
SOURCE_ONLY: no native compilation has been performed.
-/
namespace P196.OriginalCountObserver.QuietGapInverseStock

open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage
open P196.OriginalCountObserver.FirstHit89QuietGapFamily

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

private def st (g l h : Nat) (d : Int) : State := ⟨g,l,h,d,true⟩

private def z0 : State := st 0 0 0 (-1)
private def z1 : State := st 1 0 0 0
private def n1 : State := st 1 1 1 0

private def port (g l h : Fin 2) (d : Fin 10) : State :=
  st g.val l.val h.val (if g.val = 0 then -1 else Int.ofNat d.val)

private def PortShape (s : State) : Prop :=
  ∃ g l h : Fin 2, ∃ d : Fin 10, s = port g l h d

private abbrev EdgeRow := State × Nat × State

private def zeroRows : List EdgeRow :=
  [(z0,0,z0),
   (st 0 0 1 (-1),10,st 0 1 0 (-1)),
   (st 0 1 1 (-1),9,st 0 1 1 (-1)),
   (z1,0,z1),
   (z1,0,st 1 0 1 1),
   (st 1 0 1 0,10,st 1 1 0 0),
   (st 1 0 1 0,10,st 1 1 1 1),
   (st 1 1 0 0,9,st 1 1 0 9),
   (n1,9,n1)]

private def goodRows : List EdgeRow :=
  [(z0,0,z0),(z1,0,z1),(n1,9,n1)]

private def FinishCase (e : EdgeRow) (c : Option Nat) : Prop :=
  (e = (z0,0,z0) ∧ c = some 0) ∨
  (e = (z1,0,z1) ∧ c = none) ∨
  (e = (n1,9,n1) ∧ c = none)

private def TailCase (n : Nat) (s : State) (xs : List Nat)
    (t : State) (c : Option Nat) : Prop :=
  (s = z0 ∧ xs = List.replicate n 0 ∧ t = z0 ∧ c = some 0) ∨
  (s = z1 ∧ xs = List.replicate n 0 ∧ t = z1 ∧ c = none) ∨
  (s = n1 ∧ xs = List.replicate n 9 ∧ t = n1 ∧ c = none)

private theorem zero_steps_checked :
    ∀ g l h : Fin 2, ∀ d : Fin 10, ∀ q : Fin 19, ∀ b : Fin 2,
      (Transition (port g l h d) q.val
          (nextState (port g l h d) q.val b.val) ∧
        emit (port g l h d) q.val b.val = 0) ↔
      (port g l h d, q.val,
        nextState (port g l h d) q.val b.val) ∈ zeroRows := by
  decide +kernel

private theorem zero_targets_checked :
    ∀ e ∈ zeroRows, PortShape e.2.2 := by
  intro e he
  simp only [zeroRows,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0,0,0,0,rfl⟩
  · exact ⟨0,1,0,0,rfl⟩
  · exact ⟨0,1,1,0,rfl⟩
  · exact ⟨1,0,0,0,rfl⟩
  · exact ⟨1,0,1,1,rfl⟩
  · exact ⟨1,1,0,0,rfl⟩
  · exact ⟨1,1,1,1,rfl⟩
  · exact ⟨1,1,0,9,rfl⟩
  · exact ⟨1,1,1,0,rfl⟩

private theorem zero_previous_checked :
    ∀ e ∈ zeroRows, ∀ r ∈ goodRows, e.2.2 = r.2.2 → e = r := by
  decide +kernel

private theorem zero_terminal_checked :
    ∀ e ∈ zeroRows, ∀ odd : Bool, ∀ v : Fin 19,
      Terminal e.2.2 (if odd then some v.val else none) →
      terminalCenter e.2.2 (if odd then some v.val else none) = some 0 →
      FinishCase e (if odd then some v.val else none) := by
  unfold FinishCase
  decide +kernel

private theorem port_bounds {s : State} (h : PortShape s) :
    s.overflow ≤ 1 ∧ s.low ≤ 1 := by
  obtain ⟨g,l,hi,d,rfl⟩ := h
  change g.val ≤ 1 ∧ l.val ≤ 1
  exact ⟨Nat.le_of_lt_succ g.isLt, Nat.le_of_lt_succ l.isLt⟩

private theorem transition_shape {s t : State} {q : Nat}
    (hg : s.overflow ≤ 1) (hl : s.low ≤ 1) (he : Transition s q t) :
    PortShape t := by
  let g : Fin 2 := ⟨s.overflow, by omega⟩
  let l : Fin 2 := ⟨(q + s.low) / 10, by
    have hq := he.1
    omega⟩
  let h : Fin 2 := ⟨t.high, by
    have hh := he.2.2.1
    omega⟩
  let d : Fin 10 := ⟨(q + t.high) % 10, Nat.mod_lt _ (by decide)⟩
  refine ⟨g,l,h,d,?_⟩
  exact he.2.2.2.2

private theorem zero_edge_mem {s t : State} {q : Nat}
    (hs : PortShape s) (he : Transition s q t)
    (hz : emit s q t.high = 0) : (s,q,t) ∈ zeroRows := by
  obtain ⟨g,l,h,d,rfl⟩ := hs
  let q' : Fin 19 := ⟨q, by have hq := he.1; omega⟩
  let b : Fin 2 := ⟨t.high, by have hb := he.2.2.1; omega⟩
  have ht : t = nextState (port g l h d) q t.high := he.2.2.2.2
  have he' : Transition (port g l h d) q
      (nextState (port g l h d) q t.high) := by
    rw [← ht]
    exact he
  have hc := (zero_steps_checked g l h d q' b).mp ⟨he',hz⟩
  change (port g l h d,q,nextState (port g l h d) q t.high) ∈ zeroRows at hc
  rw [← ht] at hc
  exact hc

private theorem zero_terminal_case {s t : State} {q : Nat}
    (he : (s,q,t) ∈ zeroRows) (c : Option Nat)
    (ht : Terminal t c) (hc : terminalCenter t c = some 0) :
    FinishCase (s,q,t) c := by
  cases c with
  | none => exact zero_terminal_checked (s,q,t) he false 0 ht hc
  | some v =>
    have hv : v ≤ 18 := ht.2.1
    let v' : Fin 19 := ⟨v, by omega⟩
    exact zero_terminal_checked (s,q,t) he true v' ht hc

private theorem path_nil {s t : State} {xs : List Nat}
    (h : PairPath s xs [] t) : xs = [] ∧ s = t := by
  cases h
  exact ⟨rfl,rfl⟩

private theorem path_cons {s t : State} {xs ys : List Nat} {y : Nat}
    (h : PairPath s xs (y :: ys) t) :
    ∃ q zs u, xs = q :: zs ∧ Transition s q u ∧
      emit s q u.high = y ∧ PairPath u zs ys t := by
  cases h with
  | cons he hp => exact ⟨_,_,_,rfl,he,rfl,hp⟩

private theorem path_length {s t : State} {xs ys : List Nat}
    (h : PairPath s xs ys t) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simpa only [List.length_cons] using congrArg Nat.succ ih

private theorem path_overflow {s t : State} {xs ys : List Nat}
    (h : PairPath s xs ys t) : s.overflow = t.overflow := by
  induction h with
  | nil => rfl
  | @cons s u t q xs ys he hp ih =>
    have hu := congrArg State.overflow he.2.2.2.2
    change u.overflow = s.overflow at hu
    exact hu.symm.trans ih

private theorem path_end_shape {s t : State} {xs ys : List Nat}
    (hp : PairPath s xs ys t) :
    s.overflow ≤ 1 → s.low ≤ 1 → xs ≠ [] → PortShape t := by
  induction hp with
  | nil =>
    intro _ _ hn
    exact False.elim (hn rfl)
  | @cons s u t q xs ys he hp ih =>
    intro hg hl _
    have hu := transition_shape hg hl he
    by_cases hx : xs = []
    · subst xs
      cases hp
      exact hu
    · exact ih (port_bounds hu).1 (port_bounds hu).2 hx

private theorem finish_case_tail {s t : State} {q : Nat} {c : Option Nat}
    (h : FinishCase (s,q,t) c) : TailCase 1 s [q] t c := by
  rcases h with ⟨he,hc⟩ | ⟨he,hc⟩ | ⟨he,hc⟩
  · have hs := congrArg (fun e : EdgeRow => e.1) he
    have hq := congrArg (fun e : EdgeRow => e.2.1) he
    have ht := congrArg (fun e : EdgeRow => e.2.2) he
    exact Or.inl ⟨hs,congrArg (fun a => [a]) hq,ht,hc⟩
  · have hs := congrArg (fun e : EdgeRow => e.1) he
    have hq := congrArg (fun e : EdgeRow => e.2.1) he
    have ht := congrArg (fun e : EdgeRow => e.2.2) he
    exact Or.inr (Or.inl ⟨hs,congrArg (fun a => [a]) hq,ht,hc⟩)
  · have hs := congrArg (fun e : EdgeRow => e.1) he
    have hq := congrArg (fun e : EdgeRow => e.2.1) he
    have ht := congrArg (fun e : EdgeRow => e.2.2) he
    exact Or.inr (Or.inr ⟨hs,congrArg (fun a => [a]) hq,ht,hc⟩)

private theorem extend_case {n : Nat} {s u t : State} {q : Nat}
    {xs : List Nat} {c : Option Nat}
    (he : (s,q,u) ∈ zeroRows) (h : TailCase n u xs t c) :
    TailCase (n+1) s (q :: xs) t c := by
  rcases h with ⟨hu,hxs,ht,hc⟩ | ⟨hu,hxs,ht,hc⟩ | ⟨hu,hxs,ht,hc⟩
  · have hr := zero_previous_checked (s,q,u) he (z0,0,z0) (by decide) hu
    have hs := congrArg (fun e : EdgeRow => e.1) hr
    have hq := congrArg (fun e : EdgeRow => e.2.1) hr
    change q = 0 at hq
    refine Or.inl ⟨hs,?_,ht,hc⟩
    simp only [List.replicate_succ,hxs,hq]
  · have hr := zero_previous_checked (s,q,u) he (z1,0,z1) (by decide) hu
    have hs := congrArg (fun e : EdgeRow => e.1) hr
    have hq := congrArg (fun e : EdgeRow => e.2.1) hr
    change q = 0 at hq
    refine Or.inr (Or.inl ⟨hs,?_,ht,hc⟩)
    simp only [List.replicate_succ,hxs,hq]
  · have hr := zero_previous_checked (s,q,u) he (n1,9,n1) (by decide) hu
    have hs := congrArg (fun e : EdgeRow => e.1) hr
    have hq := congrArg (fun e : EdgeRow => e.2.1) hr
    change q = 9 at hq
    refine Or.inr (Or.inr ⟨hs,?_,ht,hc⟩)
    simp only [List.replicate_succ,hxs,hq]

private theorem zero_tail_cases (n : Nat) (s t : State)
    (xs : List Nat) (c : Option Nat)
    (hs : PortShape s) (hp : PairPath s xs (List.replicate (n+1) 0) t)
    (ht : Terminal t c) (hc : terminalCenter t c = some 0) :
    TailCase (n+1) s xs t c := by
  induction n generalizing s t xs c with
  | zero =>
    obtain ⟨q,zs,u,hxs,he,hz,hrest⟩ := path_cons hp
    have hrow := zero_edge_mem hs he hz
    obtain ⟨hzero,hu⟩ := path_nil hrest
    have ht' : Terminal u c := by rw [hu]; exact ht
    have hc' : terminalCenter u c = some 0 := by rw [hu]; exact hc
    have hf := finish_case_tail (zero_terminal_case hrow c ht' hc')
    rw [hxs,hzero,← hu]
    exact hf
  | succ n ih =>
    rw [List.replicate_succ] at hp
    obtain ⟨q,zs,u,hxs,he,hz,hrest⟩ := path_cons hp
    have hrow := zero_edge_mem hs he hz
    have hu := zero_targets_checked (s,q,u) hrow
    have htail := ih (s := u) (t := t) (xs := zs) (c := c) hu hrest ht hc
    rw [hxs]
    exact extend_case hrow htail

/-- Every nonempty zero-output suffix at true center zero uses exactly one
of the three original physical loops. The prefix is an actual PairPath;
its length, carry port, and terminal center are not replaced by a scalar. -/
theorem original_zero_suffix_cases
    (b n : Nat) (hb : b ≤ 1)
    (front cap xs : List Nat) (s t : State) (c : Option Nat)
    (hfront : PairPath (initial b) front cap s) (hn : front ≠ [])
    (htail : PairPath s xs (List.replicate (n+1) 0) t)
    (ht : Terminal t c) (hc : terminalCenter t c = some 0) :
    (b = 0 ∧ xs = List.replicate (n+1) 0 ∧ c = some 0) ∨
    (b = 1 ∧ xs = List.replicate (n+1) 0 ∧ c = none) ∨
    (b = 1 ∧ xs = List.replicate (n+1) 9 ∧ c = none) := by
  have hshape := path_end_shape hfront hb (by change 0 ≤ 1; decide) hn
  have hg := path_overflow hfront
  rcases zero_tail_cases n s t xs c hshape htail ht hc with
    ⟨hs,hxs,_,hc⟩ | ⟨hs,hxs,_,hc⟩ | ⟨hs,hxs,_,hc⟩
  · have he : b = 0 := by simpa only [initial,hs,z0,st] using hg
    exact Or.inl ⟨he,hxs,hc⟩
  · have he : b = 1 := by simpa only [initial,hs,z1,st] using hg
    exact Or.inr (Or.inl ⟨he,hxs,hc⟩)
  · have he : b = 1 := by simpa only [initial,hs,n1,st] using hg
    exact Or.inr (Or.inr ⟨he,hxs,hc⟩)


private theorem path_append {s t u : State} {xs ys zs ws : List Nat}
    (h : PairPath s xs ys t) (h' : PairPath t zs ws u) :
    PairPath s (xs ++ zs) (ys ++ ws) u := by
  induction h with
  | nil _ => exact h'
  | cons he ht ih => exact PairPath.cons he (ih h')

private theorem repeat_path (s : State) (a y : Nat)
    (he : Transition s a s) (hy : emit s a s.high = y) (k : Nat) :
    PairPath s (List.replicate k a) (List.replicate k y) s := by
  induction k with
  | zero => exact PairPath.nil _
  | succ k ih =>
    simpa only [List.replicate_succ,hy] using PairPath.cons he ih

private def targetCap : List Nat :=
  [8,8,1,3,2,0,0,0,2,3,1,8,8]

private theorem path_split_output {s t : State} {xs : List Nat}
    (pre suf : List Nat) (hp : PairPath s xs (pre ++ suf) t) :
    ∃ front back u, xs = front ++ back ∧
      PairPath s front pre u ∧ PairPath u back suf t := by
  induction pre generalizing s xs with
  | nil => exact ⟨[],xs,s,rfl,PairPath.nil s,hp⟩
  | cons y pre ih =>
    rw [List.cons_append] at hp
    obtain ⟨q,zs,v,hxs,he,hout,hrest⟩ := path_cons hp
    obtain ⟨front,back,u,hzs,hfront,hback⟩ := ih hrest
    refine ⟨q :: front,back,u,?_,?_,hback⟩
    · simp only [hxs,hzs,List.cons_append]
    · simpa only [hout] using PairPath.cons he hfront

private theorem ready_pair_path (w : Word) (hr : Ready w) :
    ∃ b ys t, b ≤ 1 ∧ PairPath (initial b) w.pairs ys t ∧
      Terminal t w.center ∧
      stepWord w = ⟨ys ++ (terminalExtra t w.center).toList,
        terminalCenter t w.center⟩ := by
  let L := width w
  let q := columns w
  let p := actualState L q
  have ha : Admissible L q := ready_admissible hr
  have hp : Accepts L q p := actual_accepts L q ha
  obtain ⟨b,hb,h0⟩ := hp.1
  have hpath := PairPath.ofFn (L/2) q p hp.2.1
  rw [h0] at hpath
  let ys := List.ofFn (fun i : Fin (L/2) =>
    emit (p i.val) (q i.val) (p (i.val+1)).high)
  let t := p (L/2)
  have hxs : List.ofFn (fun i : Fin (L/2) => q i.val) = w.pairs :=
    congrArg Word.pairs (ready_fold hr)
  have hc : inputCenter L q = w.center :=
    congrArg Word.center (ready_fold hr)
  have hpath' : PairPath (initial b) w.pairs ys t := by
    rw [← hxs]
    exact hpath
  have ht : Terminal t w.center := by
    rw [← hc]
    exact hp.2.2
  exact ⟨b,ys,t,hb,hpath',ht,
    (pairPath_semantics b hb w.pairs ys t w.center hpath' ht).2⟩

private theorem word_eta {w : Word} {xs : List Nat} {c : Option Nat}
    (hp : w.pairs = xs) (hc : w.center = c) : w = ⟨xs,c⟩ := by
  cases w
  cases hp
  cases hc
  rfl

/-- Three exact original prefix/loop/terminal alternatives. The finite
prefix always has length thirteen; no empirical list completeness is used. -/
def InverseGrammar (k : Nat) (p : Word) : Prop :=
  ∃ front : List Nat, front.length = 13 ∧
    ((PairPath (initial 0) front targetCap z0 ∧
        p = ⟨front ++ List.replicate k 0,some 0⟩) ∨
     (PairPath (initial 1) front targetCap z1 ∧
        p = ⟨front ++ List.replicate k 0,none⟩) ∨
     (PairPath (initial 1) front targetCap n1 ∧
        p = ⟨front ++ List.replicate k 9,none⟩))

/-- Complete all-width first inverse grammar for every positive padding
length. Both directions use the SAME original word, physical path,
overflow port, terminal center, and repeated input stock. -/
theorem family_inverse_grammar (k : Nat) (p : Word) :
    (Ready p ∧ stepWord p = family (k+1)) ↔ InverseGrammar (k+1) p := by
  constructor
  · rintro ⟨hr,he⟩
    obtain ⟨b,ys,t,hb,hpath,ht,hstep⟩ := ready_pair_path p hr
    have hout := hstep.symm.trans he
    have hc := congrArg Word.center hout
    change terminalCenter t p.center = some 0 at hc
    have hextra : terminalExtra t p.center = none := by
      cases hh : terminalExtra t p.center with
      | none => rfl
      | some a =>
        have hn := terminalExtra_some_center t p.center a hh
        rw [hc] at hn
        cases hn
    have hys := congrArg Word.pairs hout
    change ys ++ (terminalExtra t p.center).toList =
      targetCap ++ List.replicate (k+1) 0 at hys
    simp only [hextra,Option.toList_none,List.append_nil] at hys
    rw [hys] at hpath
    obtain ⟨front,back,u,hpairs,hfront,hback⟩ :=
      path_split_output targetCap (List.replicate (k+1) 0) hpath
    have hlen : front.length = 13 := path_length hfront
    have hne : front ≠ [] := by intro h; rw [h] at hlen; contradiction
    have hshape := path_end_shape hfront hb (by change 0 ≤ 1; decide) hne
    have hg := path_overflow hfront
    refine ⟨front,hlen,?_⟩
    rcases zero_tail_cases k u t back p.center hshape hback ht hc with
      ⟨hu,hstock,_,hcenter⟩ | ⟨hu,hstock,_,hcenter⟩ | ⟨hu,hstock,_,hcenter⟩
    · have hb0 : b = 0 := by simpa only [initial,hu,z0,st] using hg
      refine Or.inl ⟨?_,word_eta
        (hpairs.trans (congrArg (fun xs => front ++ xs) hstock)) hcenter⟩
      simpa only [hb0,hu] using hfront
    · have hb1 : b = 1 := by simpa only [initial,hu,z1,st] using hg
      refine Or.inr (Or.inl ⟨?_,word_eta
        (hpairs.trans (congrArg (fun xs => front ++ xs) hstock)) hcenter⟩)
      simpa only [hb1,hu] using hfront
    · have hb1 : b = 1 := by simpa only [initial,hu,n1,st] using hg
      refine Or.inr (Or.inr ⟨?_,word_eta
        (hpairs.trans (congrArg (fun xs => front ++ xs) hstock)) hcenter⟩)
      simpa only [hb1,hu] using hfront
  · rintro ⟨front,_,hcases⟩
    rcases hcases with ⟨hp,rfl⟩ | ⟨hp,rfl⟩ | ⟨hp,rfl⟩
    · have h := pairPath_semantics 0 (by decide)
        (front ++ List.replicate (k+1) 0)
        (targetCap ++ List.replicate (k+1) 0) z0 (some 0)
        (path_append hp (repeat_path z0 0 0 (by decide) (by decide) (k+1)))
        (by decide)
      change Ready (⟨front ++ List.replicate (k+1) 0,some 0⟩ : Word) ∧
        stepWord ⟨front ++ List.replicate (k+1) 0,some 0⟩ =
        ⟨(targetCap ++ List.replicate (k+1) 0) ++ [],some 0⟩ at h
      simpa only [List.append_nil] using h
    · have h := pairPath_semantics 1 (by decide)
        (front ++ List.replicate (k+1) 0)
        (targetCap ++ List.replicate (k+1) 0) z1 none
        (path_append hp (repeat_path z1 0 0 (by decide) (by decide) (k+1)))
        (by decide)
      change Ready (⟨front ++ List.replicate (k+1) 0,none⟩ : Word) ∧
        stepWord ⟨front ++ List.replicate (k+1) 0,none⟩ =
        ⟨(targetCap ++ List.replicate (k+1) 0) ++ [],some 0⟩ at h
      simpa only [List.append_nil] using h
    · have h := pairPath_semantics 1 (by decide)
        (front ++ List.replicate (k+1) 9)
        (targetCap ++ List.replicate (k+1) 0) n1 none
        (path_append hp (repeat_path n1 9 0 (by decide) (by decide) (k+1)))
        (by decide)
      change Ready (⟨front ++ List.replicate (k+1) 9,none⟩ : Word) ∧
        stepWord ⟨front ++ List.replicate (k+1) 9,none⟩ =
        ⟨(targetCap ++ List.replicate (k+1) 0) ++ [],some 0⟩ at h
      simpa only [List.append_nil] using h

/-- The observable tail projection of the exact inverse grammar. -/
theorem family_parent_normal_form (k : Nat) (p : Word)
    (hr : Ready p) (he : stepWord p = family (k+1)) :
    ∃ front : List Nat, front.length = 13 ∧
      (p = ⟨front ++ List.replicate (k+1) 0, some 0⟩ ∨
       p = ⟨front ++ List.replicate (k+1) 0, none⟩ ∨
       p = ⟨front ++ List.replicate (k+1) 9, none⟩) := by
  obtain ⟨front,hlen,h⟩ := (family_inverse_grammar k p).mp ⟨hr,he⟩
  refine ⟨front,hlen,?_⟩
  rcases h with ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

private def nineCap : List Nat := [17,0,1,2,0,0,0,0,2,1,0,17,9]

def nineParent (k : Nat) : Word :=
  ⟨nineCap ++ List.replicate k 9, none⟩

private theorem nine_prefix :
    PairPath (initial 1) nineCap targetCap n1 := by
  apply PairPath.cons (t := ⟨1,1,0,7,true⟩) (by decide)
  apply PairPath.cons (t := ⟨1,0,0,0,true⟩) (by decide)
  apply PairPath.cons (t := ⟨1,0,0,1,true⟩) (by decide)
  apply PairPath.cons (t := ⟨1,0,0,2,true⟩) (by decide)
  apply PairPath.cons (t := ⟨1,0,0,0,true⟩) (by decide)
  apply PairPath.cons (t := ⟨1,0,0,0,true⟩) (by decide)
  apply PairPath.cons (t := ⟨1,0,0,0,true⟩) (by decide)
  apply PairPath.cons (t := ⟨1,0,0,0,true⟩) (by decide)
  apply PairPath.cons (t := ⟨1,0,0,2,true⟩) (by decide)
  apply PairPath.cons (t := ⟨1,0,0,1,true⟩) (by decide)
  apply PairPath.cons (t := ⟨1,0,1,1,true⟩) (by decide)
  apply PairPath.cons (t := ⟨1,1,1,8,true⟩) (by decide)
  apply PairPath.cons (t := n1) (by decide)
  exact PairPath.nil _

private theorem nine_loop (k : Nat) :
    PairPath n1 (List.replicate k 9) (List.replicate k 0) n1 := by
  induction k with
  | zero => exact PairPath.nil _
  | succ k ih =>
    change PairPath n1 (9 :: List.replicate k 9)
      (0 :: List.replicate k 0) n1
    exact PairPath.cons (by decide : Transition n1 9 n1) ih

private theorem nine_ready_step (k : Nat) :
    Ready (nineParent k) ∧ stepWord (nineParent k) = family k := by
  have h := pairPath_semantics 1 (by decide)
    (nineCap ++ List.replicate k 9) (targetCap ++ List.replicate k 0)
    n1 none (path_append nine_prefix (nine_loop k)) (by decide)
  change Ready (nineParent k) ∧ stepWord (nineParent k) =
    ⟨(targetCap ++ List.replicate k 0) ++ [],some 0⟩ at h
  change Ready (nineParent k) ∧ stepWord (nineParent k) =
    ⟨targetCap ++ List.replicate k 0,some 0⟩
  simpa only [List.append_nil] using h

private theorem nine_mod11 (k : Nat) :
    P196.OriginalArithmeticGuard.V (nineParent k) % 11 = 0 := by
  let w := nineParent k
  have hv : P196.OriginalArithmeticGuard.V w % 33 =
      (11 * P196.OriginalArithmeticGuard.pairMod33 w.pairs) % 33 :=
    P196.OriginalArithmeticGuard.value_mod33_equals_foldedResidue33 w
  calc
    P196.OriginalArithmeticGuard.V w % 11 =
        (P196.OriginalArithmeticGuard.V w % 33) % 11 :=
      (Nat.mod_mod_of_dvd _ (by decide : 11 ∣ 33)).symm
    _ = ((11 * P196.OriginalArithmeticGuard.pairMod33 w.pairs) % 33) % 11 :=
      congrArg (fun a : Nat => a % 11) hv
    _ = (11 * P196.OriginalArithmeticGuard.pairMod33 w.pairs) % 11 :=
      Nat.mod_mod_of_dvd _ (by decide : 11 ∣ 33)
    _ = 0 := by
      simp only [Nat.mul_mod,Nat.mod_self,Nat.zero_mul,Nat.zero_mod]

private theorem nine_safe (k : Nat) :
    ¬ BadWord (width (nineParent k)) (columns (nineParent k)) := by
  rintro (hlow | hspecial)
  · have hi : 0 < width (nineParent k) := by
      simp [width,fullCoefficients,nineParent,nineCap] <;> omega
    have hh := hlow 0 hi
    have he : columns (nineParent k) 0 = 17 := rfl
    omega
  · have hh := hspecial.1
    have he : columns (nineParent k) 0 = 17 := rfl
    omega

/-- The coefficient-nine stock is a genuine ModElevenReady safe original
predecessor at every padding length, including zero. This establishes no
further history for that predecessor and no fixed-depth conclusion. -/
theorem nine_parent_original (k : Nat) :
    P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine.ModElevenReady
      (nineParent k) ∧
    ¬ BadWord (width (nineParent k)) (columns (nineParent k)) ∧
    stepWord (nineParent k) = family k :=
  ⟨⟨(nine_ready_step k).1,nine_mod11 k⟩,nine_safe k,(nine_ready_step k).2⟩

#print axioms original_zero_suffix_cases
#print axioms family_inverse_grammar
#print axioms family_parent_normal_form
#print axioms nine_parent_original

end P196.OriginalCountObserver.QuietGapInverseStock
