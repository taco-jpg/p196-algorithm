import P196.OriginalCountObserver.QuietGapCompleteCaps

/-!
Uniform original two-step ancestry exclusion for twenty-six of the complete
forty-five nine-stock caps. The padding length is arbitrary, including zero.
Both predecessor words are arbitrary Ready words, with their original widths,
centers and terminal extra coefficients retained.
The remaining nineteen caps are explicit candidates, not asserted histories.
SOURCE_ONLY: no native compilation or kernel acceptance is claimed.
-/
namespace P196.OriginalCountObserver.QuietGapNineCapsHistory

open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage
open P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine
open P196.OriginalCountObserver.QuietGapCompleteCaps

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

private def symbols : List Nat :=
  [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]

private theorem symbols_complete (q : Nat) (hq : q ≤ 18) : q ∈ symbols := by
  have h : ∀ q : Fin 19, q.val ∈ symbols := by decide
  exact h ⟨q, by omega⟩

private theorem bits_complete (b : Nat) (hb : b ≤ 1) : b ∈ [0,1] := by
  have h : ∀ b : Fin 2, b.val ∈ ([0,1] : List Nat) := by decide
  exact h ⟨b, by omega⟩

private def inverseEdges (s : State) (y : Nat) : List (Nat × State) :=
  symbols.flatMap fun q =>
    ([0,1] : List Nat).flatMap fun b =>
      if Transition s q (nextState s q b) ∧ emit s q b = y
      then [(q,nextState s q b)] else []

private def inversePrefix : State → List Nat → List (List Nat × State)
  | s, [] => [([],s)]
  | s, y :: ys =>
      (inverseEdges s y).flatMap fun e =>
        (inversePrefix e.2 ys).map fun p => (e.1 :: p.1,p.2)

private theorem inverseEdges_complete {s t : State} {q y : Nat}
    (he : Transition s q t) (hy : emit s q t.high = y) :
    (q,t) ∈ inverseEdges s y := by
  have ht : t = nextState s q t.high := he.2.2.2.2
  have hc : Transition s q (nextState s q t.high) ∧
      emit s q t.high = y := by
    refine ⟨?_,hy⟩
    rw [← ht]
    exact he
  unfold inverseEdges
  apply List.mem_flatMap.mpr
  refine ⟨q,symbols_complete q he.1,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨t.high,bits_complete t.high he.2.2.1,?_⟩
  rw [if_pos hc]
  exact List.mem_singleton.mpr (congrArg (fun u : State => (q,u)) ht)

private theorem inversePrefix_complete {s t : State} {xs ys : List Nat}
    (hp : PairPath s xs ys t) : (xs,t) ∈ inversePrefix s ys := by
  induction hp with
  | nil s =>
    change ([],s) ∈ [([],s)]
    exact List.mem_cons_self
  | @cons s t u q xs ys he ht ih =>
    rw [inversePrefix]
    apply List.mem_flatMap.mpr
    refine ⟨(q,t),inverseEdges_complete he rfl,?_⟩
    exact List.mem_map.mpr ⟨(xs,u),ih,rfl⟩

private theorem prefix_cut
    (cap extra suffix : List Nat) {s t : State} {xs ys : List Nat}
    (hp : PairPath s xs ys t)
    (he : ys ++ extra = cap ++ suffix)
    (hle : extra.length ≤ suffix.length) :
    ∃ front back u, xs = front ++ back ∧ PairPath s front cap u := by
  induction cap generalizing s xs ys with
  | nil => exact ⟨[],xs,s,rfl,PairPath.nil s⟩
  | cons a cap ih =>
    cases hp with
    | nil s =>
      have hl := congrArg List.length he
      simp only [List.nil_append,List.length_append,List.length_cons] at hl
      omega
    | @cons s u t q zs ws hedge htail =>
      have he' : emit s q u.high = a ∧ ws ++ extra = cap ++ suffix := by
        simpa only [List.cons_append,List.cons.injEq] using he
      obtain ⟨front,back,v,hzs,hfront⟩ := ih htail he'.2
      refine ⟨q :: front,back,v,?_,?_⟩
      · simp only [List.cons_append,hzs]
      · rw [← he'.1]
        exact PairPath.cons hedge hfront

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

private theorem ready_prefix (w : Word) (hr : Ready w)
    (cap suffix : List Nat) (hn : suffix ≠ [])
    (hout : (stepWord w).pairs = cap ++ suffix) :
    ∃ b front back u, b ≤ 1 ∧ w.pairs = front ++ back ∧
      PairPath (initial b) front cap u := by
  obtain ⟨b,ys,t,hb,hpath,_,hstep⟩ := ready_pair_path w hr
  have hrow := congrArg Word.pairs hstep
  change (stepWord w).pairs = ys ++ (terminalExtra t w.center).toList at hrow
  have he := hrow.symm.trans hout
  have hextra : (terminalExtra t w.center).toList.length ≤ 1 := by
    cases hh : terminalExtra t w.center <;>
      simp only [hh,Option.toList_none,Option.toList_some,
        List.length_nil,List.length_cons] <;> omega
  have hsuffix : 1 ≤ suffix.length := by
    cases suffix with
    | nil => contradiction
    | cons a tail => simp only [List.length_cons]; omega
  obtain ⟨front,back,u,hxs,hfront⟩ :=
    prefix_cut cap (terminalExtra t w.center).toList suffix
      hpath he (Nat.le_trans hextra hsuffix)
  exact ⟨b,front,back,u,hb,hxs,hfront⟩

private def forcingOutput (f : Bool) : List Nat :=
  if f then [17,9,10,11,0,0,0,0] else [17,0,1,2,0,0,0,0]

private def forcingInput (f : Bool) : List Nat :=
  if f then [8,9,15,5,0,0,0,0] else [8,10,0,1,0,0,0,0]

private def forbiddenPrefix (f : Bool) : List Nat :=
  if f then [8,9,15,5,0,0] else [8,10,0,1,0,0]

private theorem forcing_input_split (f : Bool) :
    forcingInput f = forbiddenPrefix f ++ [0,0] := by
  cases f <;> rfl

private inductive Kind where
  | forcedA | forcedB | blockedA | blockedB | blockedC | blockedD
  deriving DecidableEq

private def outPrefix : Kind → List Nat
  | .forcedA => forcingOutput false
  | .forcedB => forcingOutput true
  | .blockedA => [17,0,1,11,0,0]
  | .blockedB => [17,0,10,2,0]
  | .blockedC => [17,0,10,11,0,0,0,0,2,1,0]
  | .blockedD => [17,9,10,2,0,0,0,0,2,1,0]

private def rows : List (Kind × List Nat) :=
  [
    (.forcedA,[2,1,0,17,9]),
    (.forcedA,[2,10,0,17,9]),
    (.forcedA,[2,10,9,17,9]),
    (.forcedA,[11,1,0,17,9]),
    (.forcedA,[11,10,0,17,9]),
    (.forcedA,[11,10,9,17,9]),
    (.blockedA,[0,0,2,1,0,17,9]),
    (.blockedA,[0,0,2,10,0,17,9]),
    (.blockedA,[0,0,2,10,9,17,9]),
    (.blockedA,[0,0,11,1,0,17,9]),
    (.blockedA,[0,0,11,10,0,17,9]),
    (.blockedA,[0,0,11,10,9,17,9]),
    (.blockedB,[0,0,0,2,1,0,17,9]),
    (.blockedB,[0,0,0,2,10,0,17,9]),
    (.blockedB,[0,0,0,2,10,9,17,9]),
    (.blockedB,[0,0,0,11,1,0,17,9]),
    (.blockedB,[0,0,0,11,10,0,17,9]),
    (.blockedB,[0,0,0,11,10,9,17,9]),
    (.blockedC,[17,9]),
    (.blockedD,[17,9]),
    (.forcedB,[2,1,0,17,9]),
    (.forcedB,[2,10,0,17,9]),
    (.forcedB,[2,10,9,17,9]),
    (.forcedB,[11,1,0,17,9]),
    (.forcedB,[11,10,0,17,9]),
    (.forcedB,[11,10,9,17,9])
  ]

def excludedCaps : List (List Nat) :=
  rows.map (fun r => outPrefix r.1 ++ r.2)

def remainingCaps : List (List Nat) :=
  [
    [17,0,1,11,9,9,9,9,11,1,0,17,9],
    [17,0,1,11,9,9,9,9,11,10,0,17,9],
    [17,0,1,11,9,9,9,9,11,10,9,17,9],
    [17,0,10,11,0,0,0,0,2,10,0,17,9],
    [17,0,10,11,0,0,0,0,2,10,9,17,9],
    [17,0,10,11,0,0,0,0,11,1,0,17,9],
    [17,0,10,11,0,0,0,0,11,10,0,17,9],
    [17,0,10,11,0,0,0,0,11,10,9,17,9],
    [17,0,10,11,9,9,9,9,11,1,0,17,9],
    [17,0,10,11,9,9,9,9,11,10,0,17,9],
    [17,0,10,11,9,9,9,9,11,10,9,17,9],
    [17,9,10,2,0,0,0,0,2,10,0,17,9],
    [17,9,10,2,0,0,0,0,2,10,9,17,9],
    [17,9,10,2,0,0,0,0,11,1,0,17,9],
    [17,9,10,2,0,0,0,0,11,10,0,17,9],
    [17,9,10,2,0,0,0,0,11,10,9,17,9],
    [17,9,10,11,9,9,9,9,11,1,0,17,9],
    [17,9,10,11,9,9,9,9,11,10,0,17,9],
    [17,9,10,11,9,9,9,9,11,10,9,17,9]
  ]

def capWord (cap : List Nat) (k : Nat) : Word :=
  ⟨cap ++ List.replicate k 9,none⟩

private theorem forced_checked :
    ∀ f : Bool, ∀ b : Fin 2,
      ∀ r ∈ inversePrefix (initial b.val) (forcingOutput f),
        r.1 = forcingInput f := by
  decide +kernel

private theorem forbidden_checked :
    ∀ f : Bool, ∀ b : Fin 2,
      inversePrefix (initial b.val) (forbiddenPrefix f) = [] := by
  decide +kernel

private theorem blockedA_checked :
    ∀ b : Fin 2, inversePrefix (initial b.val) (outPrefix .blockedA) = [] := by
  decide +kernel

private theorem blockedB_checked :
    ∀ b : Fin 2, inversePrefix (initial b.val) (outPrefix .blockedB) = [] := by
  decide +kernel

private theorem blockedC_checked :
    ∀ b : Fin 2, inversePrefix (initial b.val) (outPrefix .blockedC) = [] := by
  decide +kernel

private theorem blockedD_checked :
    ∀ b : Fin 2, inversePrefix (initial b.val) (outPrefix .blockedD) = [] := by
  decide +kernel

private theorem row_tail_nonempty :
    ∀ r ∈ rows, r.2 ≠ [] := by
  decide +kernel

private theorem partition_checked :
    ∀ cap ∈ overflowNineCaps, cap ∈ excludedCaps ∨ cap ∈ remainingCaps := by
  decide +kernel

private theorem excluded_subset_checked :
    ∀ cap ∈ excludedCaps, cap ∈ overflowNineCaps := by
  decide +kernel

private theorem counts_checked :
    excludedCaps.length = 26 ∧ remainingCaps.length = 19 := by
  decide +kernel

private theorem append_nonempty {xs ys : List Nat} (h : xs ≠ []) :
    xs ++ ys ≠ [] := by
  cases xs with
  | nil => exact False.elim (h rfl)
  | cons a tail => intro he; cases he

private theorem no_image_of_prefix
    (p : Word) (hp : Ready p) (cap suffix : List Nat) (hn : suffix ≠ [])
    (hout : (stepWord p).pairs = cap ++ suffix)
    (hempty : ∀ b : Fin 2, inversePrefix (initial b.val) cap = []) : False := by
  obtain ⟨b,front,back,u,hb,_,hpath⟩ :=
    ready_prefix p hp cap suffix hn hout
  let b' : Fin 2 := ⟨b,by omega⟩
  have hm := inversePrefix_complete hpath
  have hnil := hempty b'
  change inversePrefix (initial b) cap = [] at hnil
  rw [hnil] at hm
  exact List.not_mem_nil hm

private theorem no_two_of_forced
    (f : Bool) (q p : Word) (hq : Ready q) (hp : Ready p)
    (hqp : stepWord q = p) (suffix : List Nat) (hn : suffix ≠ [])
    (hout : (stepWord p).pairs = forcingOutput f ++ suffix) : False := by
  obtain ⟨b,front,back,u,hb,hpairs,hpath⟩ :=
    ready_prefix p hp (forcingOutput f) suffix hn hout
  let b' : Fin 2 := ⟨b,by omega⟩
  have hm := inversePrefix_complete hpath
  have hf := forced_checked f b' (front,u) hm
  change front = forcingInput f at hf
  have hpair : p.pairs = forcingInput f ++ back :=
    hpairs.trans (congrArg (fun xs : List Nat => xs ++ back) hf)
  have hqout : (stepWord q).pairs =
      forbiddenPrefix f ++ ([0,0] ++ back) := by
    rw [hqp,hpair,forcing_input_split,List.append_assoc]
  exact no_image_of_prefix q hq (forbiddenPrefix f) ([0,0] ++ back)
    (by intro h; cases h) hqout (forbidden_checked f)

/-- No two genuine original Ready steps can end in any of the twenty-six
listed nine-stock caps, at any padding length or predecessor center. -/
theorem excluded_no_two_steps
    (cap : List Nat) (k : Nat) (hc : cap ∈ excludedCaps)
    (q p : Word) (hq : Ready q) (hp : Ready p)
    (hqp : stepWord q = p) (hpc : stepWord p = capWord cap k) : False := by
  change cap ∈ rows.map (fun r => outPrefix r.1 ++ r.2) at hc
  obtain ⟨r,hr,he⟩ := List.mem_map.mp hc
  have hn : r.2 ++ List.replicate k 9 ≠ [] :=
    append_nonempty (row_tail_nonempty r hr)
  have hout : (stepWord p).pairs =
      outPrefix r.1 ++ (r.2 ++ List.replicate k 9) := by
    rw [hpc]
    change cap ++ List.replicate k 9 =
      outPrefix r.1 ++ (r.2 ++ List.replicate k 9)
    rw [← he,List.append_assoc]
  rcases r with ⟨tag,rest⟩
  cases tag with
  | forcedA => exact no_two_of_forced false q p hq hp hqp _ hn hout
  | forcedB => exact no_two_of_forced true q p hq hp hqp _ hn hout
  | blockedA => exact no_image_of_prefix p hp _ _ hn hout blockedA_checked
  | blockedB => exact no_image_of_prefix p hp _ _ hn hout blockedB_checked
  | blockedC => exact no_image_of_prefix p hp _ _ hn hout blockedC_checked
  | blockedD => exact no_image_of_prefix p hp _ _ hn hout blockedD_checked

/-- The corresponding H2 exclusion consumes the SAME two original parents. -/
theorem excluded_not_history_two
    (cap : List Nat) (k : Nat) (hc : cap ∈ excludedCaps) :
    ¬ ModElevenHistory 2 (capWord cap k) := by
  rintro ⟨p,hp,hpc,q,hq,hqp,_⟩
  exact excluded_no_two_steps cap k hc q p hq.1 hp.1 hqp hpc

/-- Any H2 member of the complete forty-five-cap class must lie in the
explicit nineteen-cap remainder. No history is asserted for that remainder. -/
theorem history_two_requires_remaining
    (cap : List Nat) (k : Nat) (hc : cap ∈ overflowNineCaps)
    (hh : ModElevenHistory 2 (capWord cap k)) : cap ∈ remainingCaps := by
  rcases partition_checked cap hc with he | hr
  · exact False.elim (excluded_not_history_two cap k he hh)
  · exact hr

#print axioms excluded_no_two_steps
#print axioms excluded_not_history_two
#print axioms history_two_requires_remaining

end P196.OriginalCountObserver.QuietGapNineCapsHistory
