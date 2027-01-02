import P196.OriginalCountObserver.QuietGapCompleteCaps

/-!
Exact original path profile for every positive zero padding.
The three Ready-parent regimes are retained together with the nonterminal
overflow shadow and the genuine terminal-extra branch. No observer bank
indices, history assumption, or singleton conclusion occur.
-/
namespace P196.OriginalCountObserver.QuietGapRawPhysicalProfile

open Agent107.FoldedTransducer
open P196.OriginalForwardImage
open P196.OriginalCountObserver.QuietGapCompleteCaps

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def outputCap : List Nat := [8,8,1,3,2,0,0,0,2,3,1,8,8]

def zeroState : State := ⟨0,0,0,-1,true⟩
def overflowState : State := ⟨1,0,0,0,true⟩
def shadowState : State := ⟨1,0,1,1,true⟩
def nineState : State := ⟨1,1,1,0,true⟩

private def ports : List State :=
  [zeroState,overflowState,shadowState,nineState]

private theorem path_cons {s t : State} {xs ys : List Nat} {y : Nat}
    (h : PairPath s xs (y :: ys) t) :
    ∃ q zs u, xs = q :: zs ∧ Transition s q u ∧
      emit s q u.high = y ∧ PairPath u zs ys t := by
  cases h with
  | cons he hp => exact ⟨_,_,_,rfl,he,rfl,hp⟩

private theorem path_append {s t u : State} {xs ys zs ws : List Nat}
    (h : PairPath s xs ys t) (h' : PairPath t zs ws u) :
    PairPath s (xs ++ zs) (ys ++ ws) u := by
  induction h with
  | nil _ => exact h'
  | cons he ht ih => exact PairPath.cons he (ih h')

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

private theorem path_overflow {s t : State} {xs ys : List Nat}
    (h : PairPath s xs ys t) : s.overflow = t.overflow := by
  induction h with
  | nil => rfl
  | @cons s u t q xs ys he hp ih =>
    have hu := congrArg State.overflow he.2.2.2.2
    change u.overflow = s.overflow at hu
    exact hu.symm.trans ih

private def StepCover (src : List State) (o : Nat)
    (dst : List State) : Prop :=
  ∀ s ∈ src, ∀ q : Fin 19, ∀ b : Fin 2,
    Transition s q.val (nextState s q.val b.val) →
    emit s q.val b.val = o →
    nextState s q.val b.val ∈ dst

private instance (src dst : List State) (o : Nat) :
    Decidable (StepCover src o dst) := by
  unfold StepCover
  infer_instance

private theorem step_cover_sound {src dst : List State} {o : Nat}
    (h : StepCover src o dst) {s t : State} {q : Nat}
    (hs : s ∈ src) (he : Transition s q t)
    (ho : emit s q t.high = o) : t ∈ dst := by
  let q' : Fin 19 := ⟨q,by have hq := he.1; omega⟩
  let b' : Fin 2 := ⟨t.high,by have hb := he.2.2.1; omega⟩
  have ht : t = nextState s q t.high := he.2.2.2.2
  have htr : Transition s q'.val (nextState s q'.val b'.val) := by
    change Transition s q (nextState s q t.high)
    rw [← ht]
    exact he
  have hout : emit s q'.val b'.val = o := ho
  have hm := h s hs q' b' htr hout
  change nextState s q t.high ∈ dst at hm
  rw [← ht] at hm
  exact hm

private inductive Covers : List State → List Nat → List State → Prop
  | nil {src : List State} : Covers src [] src
  | cons {src mid dst : List State} {o : Nat} {os : List Nat}
      (head : StepCover src o mid) (tail : Covers mid os dst) :
      Covers src (o :: os) dst

private theorem covers_sound {src dst : List State} {ys : List Nat}
    (hc : Covers src ys dst) {s t : State} {xs : List Nat}
    (hs : s ∈ src) (hp : PairPath s xs ys t) : t ∈ dst := by
  induction hc generalizing s t xs with
  | nil =>
    cases hp
    exact hs
  | @cons src mid dst o os hstep htail ih =>
    obtain ⟨q,zs,u,_,he,hout,hrest⟩ := path_cons hp
    exact ih (step_cover_sound hstep hs he hout) hrest

private theorem covers_append {src mid dst : List State}
    {xs ys : List Nat} (h : Covers src xs mid) (h' : Covers mid ys dst) :
    Covers src (xs ++ ys) dst := by
  induction h with
  | nil => exact h'
  | cons hh ht ih => exact Covers.cons hh (ih h')

private def level00 : List State := [initial 0,initial 1]

private def level01 : List State :=
  [⟨0,0,0,-1,true⟩,
   ⟨1,1,0,7,true⟩,
   ⟨1,1,1,8,true⟩]

private def level02 : List State :=
  [⟨0,0,0,-1,true⟩,
   ⟨1,0,0,0,true⟩,
   ⟨1,0,1,1,true⟩,
   ⟨1,1,1,0,true⟩]

private def level03 : List State :=
  [⟨0,0,1,-1,true⟩,
   ⟨1,1,0,0,true⟩,
   ⟨1,1,1,1,true⟩,
   ⟨1,0,0,1,true⟩,
   ⟨1,0,1,2,true⟩]

private def level04 : List State :=
  [⟨1,1,0,1,true⟩,
   ⟨1,1,1,2,true⟩,
   ⟨0,1,1,-1,true⟩,
   ⟨1,0,0,2,true⟩,
   ⟨1,0,1,3,true⟩]

private def level05 : List State :=
  [⟨0,1,1,-1,true⟩,
   ⟨1,0,0,0,true⟩,
   ⟨1,0,1,1,true⟩,
   ⟨1,1,1,0,true⟩]

private def level06 : List State :=
  [⟨0,1,1,-1,true⟩,
   ⟨1,0,0,0,true⟩,
   ⟨1,0,1,1,true⟩,
   ⟨1,1,1,0,true⟩]

private def level07 : List State :=
  [⟨0,1,1,-1,true⟩,
   ⟨1,0,0,0,true⟩,
   ⟨1,0,1,1,true⟩,
   ⟨1,1,1,0,true⟩]

private def level08 : List State :=
  [⟨0,1,1,-1,true⟩,
   ⟨1,0,0,0,true⟩,
   ⟨1,0,1,1,true⟩,
   ⟨1,1,1,0,true⟩]

private def level09 : List State :=
  [⟨1,1,0,1,true⟩,
   ⟨1,1,1,2,true⟩,
   ⟨0,1,1,-1,true⟩,
   ⟨1,0,0,2,true⟩,
   ⟨1,0,1,3,true⟩]

private def level10 : List State :=
  [⟨1,1,0,0,true⟩,
   ⟨1,1,1,1,true⟩,
   ⟨0,1,0,-1,true⟩,
   ⟨1,0,0,1,true⟩,
   ⟨1,0,1,2,true⟩]

private def level11 : List State :=
  [⟨0,0,0,-1,true⟩,
   ⟨1,0,0,0,true⟩,
   ⟨1,0,1,1,true⟩,
   ⟨1,1,1,0,true⟩]

private def level12 : List State :=
  [⟨0,0,0,-1,true⟩,
   ⟨1,1,0,7,true⟩,
   ⟨1,1,1,8,true⟩,
   ⟨1,0,0,8,true⟩,
   ⟨1,0,1,9,true⟩]

private def level13 : List State := ports

private theorem prefix_00_checked :
    StepCover level00 8 level01 := by
  decide +kernel

private theorem prefix_01_checked :
    StepCover level01 8 level02 := by
  decide +kernel

private theorem prefix_02_checked :
    StepCover level02 1 level03 := by
  decide +kernel

private theorem prefix_03_checked :
    StepCover level03 3 level04 := by
  decide +kernel

private theorem prefix_04_checked :
    StepCover level04 2 level05 := by
  decide +kernel

private theorem prefix_05_checked :
    StepCover level05 0 level06 := by
  decide +kernel

private theorem prefix_06_checked :
    StepCover level06 0 level07 := by
  decide +kernel

private theorem prefix_07_checked :
    StepCover level07 0 level08 := by
  decide +kernel

private theorem prefix_08_checked :
    StepCover level08 2 level09 := by
  decide +kernel

private theorem prefix_09_checked :
    StepCover level09 3 level10 := by
  decide +kernel

private theorem prefix_10_checked :
    StepCover level10 1 level11 := by
  decide +kernel

private theorem prefix_11_checked :
    StepCover level11 8 level12 := by
  decide +kernel

private theorem prefix_12_checked :
    StepCover level12 8 level13 := by
  decide +kernel

private theorem cap_cover : Covers [initial 0,initial 1] outputCap ports := by
  exact Covers.cons prefix_00_checked (Covers.cons prefix_01_checked (Covers.cons prefix_02_checked (Covers.cons prefix_03_checked (Covers.cons prefix_04_checked (Covers.cons prefix_05_checked (Covers.cons prefix_06_checked (Covers.cons prefix_07_checked (Covers.cons prefix_08_checked (Covers.cons prefix_09_checked (Covers.cons prefix_10_checked (Covers.cons prefix_11_checked (Covers.cons prefix_12_checked (Covers.nil)))))))))))))

private theorem zero_cover_checked : StepCover ports 0 ports := by
  decide +kernel

private theorem zeros_cover (k : Nat) :
    Covers ports (List.replicate k 0) ports := by
  induction k with
  | zero => exact Covers.nil
  | succ k ih =>
    simpa only [List.replicate_succ] using Covers.cons zero_cover_checked ih

private theorem initial_mem (b : Nat) (hb : b ≤ 1) :
    initial b ∈ [initial 0,initial 1] := by
  have h : b = 0 ∨ b = 1 := by omega
  rcases h with rfl | rfl
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self

/-- Every original prefix at every padding length ends at one of these
four physical states; the shadow is deliberately retained. -/
theorem family_path_endpoints (b k : Nat) (hb : b ≤ 1)
    (xs : List Nat) (t : State)
    (hp : PairPath (initial b) xs
      (outputCap ++ List.replicate k 0) t) :
    t = zeroState ∨ t = overflowState ∨ t = shadowState ∨ t = nineState := by
  have h := covers_sound (covers_append cap_cover (zeros_cover k))
    (initial_mem b hb) hp
  simpa only [ports,List.mem_cons,List.not_mem_nil,or_false] using h

private def ZeroCase (s : State) (q : Nat) (t : State) : Prop :=
  (s = zeroState ∧ q = 0 ∧ t = zeroState) ∨
  (s = overflowState ∧ q = 0 ∧ (t = overflowState ∨ t = shadowState)) ∨
  (s = nineState ∧ q = 9 ∧ t = nineState)

private instance (s t : State) (q : Nat) :
    Decidable (ZeroCase s q t) := by
  unfold ZeroCase
  infer_instance

private theorem zero_cases_checked :
    ∀ s ∈ ports, ∀ q : Fin 19, ∀ b : Fin 2,
      Transition s q.val (nextState s q.val b.val) →
      emit s q.val b.val = 0 →
      ZeroCase s q.val (nextState s q.val b.val) := by
  decide +kernel

private theorem zero_cases {s t : State} {q : Nat}
    (hs : s ∈ ports) (he : Transition s q t)
    (ho : emit s q t.high = 0) : ZeroCase s q t := by
  let q' : Fin 19 := ⟨q,by have hq := he.1; omega⟩
  let b' : Fin 2 := ⟨t.high,by have hb := he.2.2.1; omega⟩
  have ht : t = nextState s q t.high := he.2.2.2.2
  have htr : Transition s q'.val (nextState s q'.val b'.val) := by
    change Transition s q (nextState s q t.high)
    rw [← ht]
    exact he
  have hout : emit s q'.val b'.val = 0 := ho
  have h := zero_cases_checked s hs q' b' htr hout
  change ZeroCase s q (nextState s q t.high) at h
  rw [← ht] at h
  exact h

private def loopKeys : List (State × Nat) :=
  [(zeroState,0),(overflowState,0),(nineState,9)]

private theorem zero_previous_checked :
    ∀ a ∈ loopKeys, ∀ s ∈ ports, ∀ q : Fin 19, ∀ b : Fin 2,
      Transition s q.val (nextState s q.val b.val) →
      emit s q.val b.val = 0 →
      nextState s q.val b.val = a.1 →
      s = a.1 ∧ q.val = a.2 := by
  decide +kernel

private theorem zero_previous {s t : State} {q : Nat}
    (a : State × Nat) (ha : a ∈ loopKeys)
    (hs : s ∈ ports) (he : Transition s q t)
    (ho : emit s q t.high = 0) (ht : t = a.1) :
    s = a.1 ∧ q = a.2 := by
  let q' : Fin 19 := ⟨q,by have hq := he.1; omega⟩
  let b' : Fin 2 := ⟨t.high,by have hb := he.2.2.1; omega⟩
  have hn : t = nextState s q t.high := he.2.2.2.2
  have htr : Transition s q'.val (nextState s q'.val b'.val) := by
    change Transition s q (nextState s q t.high)
    rw [← hn]
    exact he
  have hout : emit s q'.val b'.val = 0 := ho
  have hend : nextState s q'.val b'.val = a.1 := hn.symm.trans ht
  exact zero_previous_checked a ha s hs q' b' htr hout hend

private def RawTail (n : Nat) (s : State) (xs : List Nat)
    (t : State) : Prop :=
  (s = zeroState ∧ xs = List.replicate n 0 ∧ t = zeroState) ∨
  (s = overflowState ∧ xs = List.replicate n 0 ∧
    (t = overflowState ∨ t = shadowState)) ∨
  (s = nineState ∧ xs = List.replicate n 9 ∧ t = nineState)

private theorem extend_raw_tail {n : Nat} {s u t : State}
    {q : Nat} {xs : List Nat}
    (hs : s ∈ ports) (he : Transition s q u)
    (ho : emit s q u.high = 0) (h : RawTail n u xs t) :
    RawTail (n+1) s (q :: xs) t := by
  rcases h with ⟨hu,hxs,ht⟩ | ⟨hu,hxs,ht⟩ | ⟨hu,hxs,ht⟩
  · obtain ⟨hs,hq⟩ := zero_previous
      (zeroState,0) (by decide) hs he ho hu
    change q = 0 at hq
    refine Or.inl ⟨hs,?_,ht⟩
    simp only [List.replicate_succ,hxs,hq]
  · obtain ⟨hs,hq⟩ := zero_previous
      (overflowState,0) (by decide) hs he ho hu
    change q = 0 at hq
    refine Or.inr (Or.inl ⟨hs,?_,ht⟩)
    simp only [List.replicate_succ,hxs,hq]
  · obtain ⟨hs,hq⟩ := zero_previous
      (nineState,9) (by decide) hs he ho hu
    change q = 9 at hq
    refine Or.inr (Or.inr ⟨hs,?_,ht⟩)
    simp only [List.replicate_succ,hxs,hq]

private theorem raw_zero_tail (n : Nat) {s t : State} {xs : List Nat}
    (hs : s ∈ ports)
    (hp : PairPath s xs (List.replicate (n+1) 0) t) :
    RawTail (n+1) s xs t := by
  induction n generalizing s t xs with
  | zero =>
    change PairPath s xs [0] t at hp
    obtain ⟨q,zs,u,hxs,he,hout,hrest⟩ := path_cons hp
    have hend : zs = [] ∧ u = t := by
      cases hrest
      exact ⟨rfl,rfl⟩
    rcases hend with ⟨rfl,rfl⟩
    have h := zero_cases hs he hout
    rcases h with ⟨hs,hq,ht⟩ | ⟨hs,hq,ht⟩ | ⟨hs,hq,ht⟩
    · refine Or.inl ⟨hs,?_,ht⟩
      simpa only [List.replicate_succ,List.replicate_zero,hq] using hxs
    · refine Or.inr (Or.inl ⟨hs,?_,ht⟩)
      simpa only [List.replicate_succ,List.replicate_zero,hq] using hxs
    · refine Or.inr (Or.inr ⟨hs,?_,ht⟩)
      simpa only [List.replicate_succ,List.replicate_zero,hq] using hxs
  | succ n ih =>
    rw [List.replicate_succ] at hp
    obtain ⟨q,zs,u,hxs,he,hout,hrest⟩ := path_cons hp
    have hu : u ∈ ports := step_cover_sound zero_cover_checked hs he hout
    have htail := ih hu hrest
    rw [hxs]
    exact extend_raw_tail hs he hout htail

private theorem repeat_path (s : State) (q o : Nat)
    (he : Transition s q s) (ho : emit s q s.high = o) (k : Nat) :
    PairPath s (List.replicate k q) (List.replicate k o) s := by
  induction k with
  | zero => exact PairPath.nil s
  | succ k ih =>
    simpa only [List.replicate_succ,ho] using PairPath.cons he ih

private theorem shadow_path (k : Nat) :
    PairPath overflowState (List.replicate (k+1) 0)
      (List.replicate (k+1) 0) shadowState := by
  induction k with
  | zero =>
    exact PairPath.cons (by decide) (PairPath.nil shadowState)
  | succ k ih =>
    have he : Transition overflowState 0 overflowState := by decide
    simpa only [List.replicate_succ] using PairPath.cons he ih

/-- Exact raw live path grammar. Unlike complete Ready-parent grammar,
the last zero step may end at the nonterminal shadow state. -/
theorem family_live_path_exact (k b : Nat) (hb : b ≤ 1)
    (xs : List Nat) (t : State) :
    PairPath (initial b) xs
      (outputCap ++ List.replicate (k+1) 0) t ↔
    (b = 0 ∧ ∃ front ∈ zeroCaps,
      xs = front ++ List.replicate (k+1) 0 ∧ t = zeroState) ∨
    (b = 1 ∧ ∃ front ∈ overflowZeroCaps,
      xs = front ++ List.replicate (k+1) 0 ∧
        (t = overflowState ∨ t = shadowState)) ∨
    (b = 1 ∧ ∃ front ∈ overflowNineCaps,
      xs = front ++ List.replicate (k+1) 9 ∧ t = nineState) := by
  constructor
  · intro hp
    obtain ⟨front,back,u,hxs,hfront,hback⟩ :=
      path_split_output outputCap (List.replicate (k+1) 0) hp
    have hu : u ∈ ports := covers_sound cap_cover (initial_mem b hb) hfront
    have hg : b = u.overflow := by
      simpa only [initial] using path_overflow hfront
    rcases raw_zero_tail k hu hback with
      ⟨hu,hback,ht⟩ | ⟨hu,hback,ht⟩ | ⟨hu,hback,ht⟩
    · have hb0 : b = 0 := by simpa only [hu,zeroState] using hg
      have hm : front ∈ zeroCaps := (zero_caps_exact front).mpr
        (by simpa only [hb0,hu,zeroState,outputCap] using hfront)
      refine Or.inl ⟨hb0,front,hm,?_,ht⟩
      simpa only [hback] using hxs
    · have hb1 : b = 1 := by simpa only [hu,overflowState] using hg
      have hm : front ∈ overflowZeroCaps := (overflow_zero_caps_exact front).mpr
        (by simpa only [hb1,hu,overflowState,outputCap] using hfront)
      refine Or.inr (Or.inl ⟨hb1,front,hm,?_,ht⟩)
      simpa only [hback] using hxs
    · have hb1 : b = 1 := by simpa only [hu,nineState] using hg
      have hm : front ∈ overflowNineCaps := (overflow_nine_caps_exact front).mpr
        (by simpa only [hb1,hu,nineState,outputCap] using hfront)
      refine Or.inr (Or.inr ⟨hb1,front,hm,?_,ht⟩)
      simpa only [hback] using hxs
  · rintro (⟨rfl,front,hm,rfl,rfl⟩ | ⟨rfl,front,hm,rfl,ht⟩ |
      ⟨rfl,front,hm,rfl,rfl⟩)
    · exact path_append ((zero_caps_exact front).mp hm)
        (repeat_path zeroState 0 0 (by decide) (by decide) (k+1))
    · rcases ht with rfl | rfl
      · exact path_append ((overflow_zero_caps_exact front).mp hm)
          (repeat_path overflowState 0 0 (by decide) (by decide) (k+1))
      · exact path_append ((overflow_zero_caps_exact front).mp hm) (shadow_path k)
    · exact path_append ((overflow_nine_caps_exact front).mp hm)
        (repeat_path nineState 9 0 (by decide) (by decide) (k+1))


/-- The true zero-stock overflow endpoint is exact even with no padding. -/
theorem family_overflow_path_exact (k b : Nat) (hb : b ≤ 1)
    (xs : List Nat) :
    PairPath (initial b) xs
      (outputCap ++ List.replicate k 0) overflowState ↔
      b = 1 ∧ ∃ front ∈ overflowZeroCaps,
        xs = front ++ List.replicate k 0 := by
  constructor
  · intro hp
    cases k with
    | zero =>
      have h : PairPath (initial b) xs outputCap overflowState := by
        simpa only [List.replicate_zero,List.append_nil] using hp
      have hb1 : b = 1 := by
        simpa only [initial,overflowState] using path_overflow h
      refine ⟨hb1,xs,?_,?_⟩
      · exact (overflow_zero_caps_exact xs).mpr
          (by simpa only [hb1,outputCap,overflowState] using h)
      · simp only [List.replicate_zero,List.append_nil]
    | succ k =>
      rcases (family_live_path_exact k b hb xs overflowState).mp hp with
        ⟨_,front,hm,hxs,ht⟩ | ⟨hb1,front,hm,hxs,_⟩ | ⟨_,front,hm,hxs,ht⟩
      · have hn : overflowState ≠ zeroState := by decide
        exact False.elim (hn ht)
      · exact ⟨hb1,front,hm,hxs⟩
      · have hn : overflowState ≠ nineState := by decide
        exact False.elim (hn ht)
  · rintro ⟨rfl,front,hm,rfl⟩
    exact path_append ((overflow_zero_caps_exact front).mp hm)
      (repeat_path overflowState 0 0 (by decide) (by decide) k)

private theorem terminal_zero_checked :
    ∀ s ∈ ports, ∀ c : Fin 19,
      Terminal s (some c.val) →
      terminalExtra s (some c.val) = some 0 →
      s = overflowState ∧ c.val = 0 := by
  decide +kernel

/-- Exact terminal-extra branch for the final output zero. The SAME
zero-stock cap has one fewer input pair than the corresponding live branch,
and its input center is genuinely some0. -/
theorem family_terminal_extra_exact (k b : Nat) (hb : b ≤ 1)
    (xs : List Nat) (t : State) (c : Option Nat) :
    (PairPath (initial b) xs (outputCap ++ List.replicate k 0) t ∧
      Terminal t c ∧ terminalExtra t c = some 0) ↔
    (b = 1 ∧ ∃ front ∈ overflowZeroCaps,
      xs = front ++ List.replicate k 0 ∧
      t = overflowState ∧ c = some 0) := by
  constructor
  · rintro ⟨hp,ht,hextra⟩
    have hports : t ∈ ports := by
      simpa only [ports,List.mem_cons,List.not_mem_nil,or_false] using
        family_path_endpoints b k hb xs t hp
    cases c with
    | none =>
      have hn : terminalExtra t none = none := by
        unfold terminalExtra
        split <;> rfl
      rw [hn] at hextra
      cases hextra
    | some c =>
      let c' : Fin 19 := ⟨c,by have hc := ht.2.1; omega⟩
      obtain ⟨hs,hc⟩ := terminal_zero_checked t hports c' ht hextra
      change c = 0 at hc
      subst t
      subst c
      obtain ⟨hb1,front,hm,hxs⟩ :=
        (family_overflow_path_exact k b hb xs).mp hp
      exact ⟨hb1,front,hm,hxs,rfl,rfl⟩
  · rintro ⟨rfl,front,hm,rfl,rfl,rfl⟩
    refine ⟨?_,by decide,by decide⟩
    exact path_append ((overflow_zero_caps_exact front).mp hm)
      (repeat_path overflowState 0 0 (by decide) (by decide) k)

/-- Both physical endpoints occur for the SAME complete input word.
Dropping the shadow would change the raw reached-node predicate. -/
theorem family_shadow_same_input (k : Nat) (front : List Nat)
    (hm : front ∈ overflowZeroCaps) :
    PairPath (initial 1) (front ++ List.replicate (k+1) 0)
      (outputCap ++ List.replicate (k+1) 0) overflowState ∧
    PairPath (initial 1) (front ++ List.replicate (k+1) 0)
      (outputCap ++ List.replicate (k+1) 0) shadowState := by
  constructor
  · exact path_append ((overflow_zero_caps_exact front).mp hm)
      (repeat_path overflowState 0 0 (by decide) (by decide) (k+1))
  · exact path_append ((overflow_zero_caps_exact front).mp hm) (shadow_path k)

#print axioms family_path_endpoints
#print axioms family_live_path_exact
#print axioms family_overflow_path_exact
#print axioms family_terminal_extra_exact
#print axioms family_shadow_same_input

end P196.OriginalCountObserver.QuietGapRawPhysicalProfile
