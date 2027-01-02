import P196.OriginalCountObserver.QuietGapInverseStock

/-!
Uniform original two-step ancestry obstruction for the explicit nine-stock
parent. The proof retains both initial overflow bits and the original
terminal extra coefficient. It does not classify the other prefix caps in
InverseGrammar and does not exclude the entire quiet-gap family.
SOURCE_ONLY: native compilation has not been performed.
-/
namespace P196.OriginalCountObserver.QuietGapNineParentObstruction

open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage
open P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine
open P196.OriginalCountObserver.QuietGapInverseStock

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

private def nineOutputCap : List Nat :=
  [17,0,1,2,0,0,0,0,2,1,0,17]

private def forcedInputCap : List Nat :=
  [8,10,0,1,0,0,0,0,1,0,10,8]

private def forbiddenCap : List Nat := [8,10,0,1,0,0]

private theorem nine_prefix_checked :
    ∀ b : Fin 2, ∀ r ∈ inversePrefix (initial b.val) nineOutputCap,
      r.1 = forcedInputCap := by
  decide +kernel

private theorem forbidden_prefix_checked :
    ∀ b : Fin 2, inversePrefix (initial b.val) forbiddenCap = [] := by
  decide +kernel

/-- Every original Ready predecessor of the explicit nine-stock parent
has the same twelve-symbol input prefix, for every padding length.
The possible terminal extra is retained in ready_prefix. -/
theorem nine_parent_predecessor_prefix (k : Nat) (p : Word)
    (hp : Ready p) (he : stepWord p = nineParent k) :
    ∃ tail : List Nat,
      p.pairs = [8,10,0,1,0,0,0,0,1,0,10,8] ++ tail := by
  have hout : (stepWord p).pairs =
      nineOutputCap ++ (9 :: List.replicate k 9) := by
    rw [he]
    rfl
  obtain ⟨b,front,back,u,hb,hpairs,hpath⟩ :=
    ready_prefix p hp nineOutputCap (9 :: List.replicate k 9)
      (by intro h; cases h) hout
  let b' : Fin 2 := ⟨b,by omega⟩
  have hm := inversePrefix_complete hpath
  have hf := nine_prefix_checked b' (front,u) hm
  change front = forcedInputCap at hf
  refine ⟨back,?_⟩
  exact hpairs.trans (congrArg (fun xs : List Nat => xs ++ back) hf)

private theorem forbidden_prefix_not_image (p q : Word)
    (hq : Ready q) (he : stepWord q = p)
    (tail : List Nat) (hn : tail ≠ [])
    (hp : p.pairs = forbiddenCap ++ tail) : False := by
  have hout : (stepWord q).pairs = forbiddenCap ++ tail := by
    rw [he]
    exact hp
  obtain ⟨b,front,back,u,hb,_,hpath⟩ :=
    ready_prefix q hq forbiddenCap tail hn hout
  let b' : Fin 2 := ⟨b,by omega⟩
  have hm := inversePrefix_complete hpath
  have hnil := forbidden_prefix_checked b'
  change inversePrefix (initial b) forbiddenCap = [] at hnil
  rw [hnil] at hm
  exact List.not_mem_nil hm

/-- No two genuine original Ready steps can end at nineParent k.
No condition is imposed on the two predecessors' widths or centers. -/
theorem nine_parent_no_two_original_steps
    (k : Nat) (q p : Word) (hq : Ready q) (hp : Ready p)
    (hqp : stepWord q = p) (hpn : stepWord p = nineParent k) : False := by
  obtain ⟨tail,he⟩ := nine_parent_predecessor_prefix k p hp hpn
  apply forbidden_prefix_not_image p q hq hqp
    ([0,0,1,0,10,8] ++ tail) (by intro h; cases h)
  exact he

/-- The explicit stock-nine predecessor has uniformly bounded original
history even though it is a genuine safe mod11-valid parent of family k. -/
theorem nine_parent_not_history_two (k : Nat) :
    ¬ ModElevenHistory 2 (nineParent k) := by
  rintro ⟨p,hp,hpn,q,hq,hqp,_⟩
  exact nine_parent_no_two_original_steps k q p hq.1 hp.1 hqp hpn

#print axioms nine_parent_predecessor_prefix
#print axioms nine_parent_no_two_original_steps
#print axioms nine_parent_not_history_two

end P196.OriginalCountObserver.QuietGapNineParentObstruction
