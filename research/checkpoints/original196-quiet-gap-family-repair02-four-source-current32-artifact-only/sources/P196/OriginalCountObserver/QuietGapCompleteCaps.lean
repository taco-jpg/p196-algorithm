import P196.OriginalCountObserver.QuietGapInverseStock

/-!
The complete finite thirteen-symbol prefix set for every positive-length
quiet-gap inverse. All 1/75/45 cap rows are retained. The four shared
five-symbol suffix checks avoid expanding a full inverse computation
inside every cap proof. Every word uses the SAME original prefix,
physical endpoint, zero/nine stock, and terminal center.
SOURCE_ONLY: no Lean execution or native acceptance is claimed.
-/
namespace P196.OriginalCountObserver.QuietGapCompleteCaps

open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage
open P196.OriginalCountObserver.FirstHit89QuietGapFamily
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


private theorem inverseEdges_sound {s t : State} {q y : Nat}
    (h : (q,t) ∈ inverseEdges s y) :
    Transition s q t ∧ emit s q t.high = y := by
  unfold inverseEdges at h
  obtain ⟨a,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨b,_,h⟩ := List.mem_flatMap.mp h
  split at h
  next hc =>
    have he : (q,t) = (a,nextState s a b) := List.mem_singleton.mp h
    rcases Prod.mk.inj he with ⟨rfl,rfl⟩
    exact hc
  next _ => exact False.elim (List.not_mem_nil h)

private theorem inversePrefix_sound {s t : State} {xs ys : List Nat}
    (h : (xs,t) ∈ inversePrefix s ys) : PairPath s xs ys t := by
  induction ys generalizing s xs t with
  | nil =>
    have he : (xs,t) = ([],s) := List.mem_singleton.mp h
    rcases Prod.mk.inj he with ⟨rfl,rfl⟩
    exact PairPath.nil _
  | cons y ys ih =>
    rw [inversePrefix] at h
    obtain ⟨⟨q,u⟩,hedge,hmap⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨zs,v⟩,htail,he⟩ := List.mem_map.mp hmap
    rcases Prod.mk.inj he with ⟨rfl,rfl⟩
    obtain ⟨htrans,hout⟩ := inverseEdges_sound hedge
    have hp := PairPath.cons htrans (ih htail)
    simpa only [hout] using hp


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

private def familyCap : List Nat := [8,8,1,3,2,0,0,0,2,3,1,8,8]

private def leftOutput : List Nat := [8,8,1,3,2,0,0,0]

private def rightOutput : List Nat := [2,3,1,8,8]

private def port0 : State := ⟨0,1,1,-1,true⟩

private def port1 : State := ⟨1,0,0,0,true⟩

private def port2 : State := ⟨1,0,1,1,true⟩

private def port3 : State := ⟨1,1,1,0,true⟩

private def ports : List State := [port0,port1,port2,port3]

private def leftRows0 : List (List Nat × State) :=
  [
    ([4,4,0,11,10,9,9,9],⟨0,1,1,-1,true⟩)
  ]

private def leftRows1 : List (List Nat × State) :=
  [
    ([17,0,1,2,0,0,0,0],⟨1,0,0,0,true⟩),
    ([17,0,1,2,0,0,0,0],⟨1,0,1,1,true⟩),
    ([17,0,1,11,0,0,0,0],⟨1,0,0,0,true⟩),
    ([17,0,1,11,0,0,0,0],⟨1,0,1,1,true⟩),
    ([17,0,1,11,9,9,9,9],⟨1,1,1,0,true⟩),
    ([17,0,10,2,0,0,0,0],⟨1,0,0,0,true⟩),
    ([17,0,10,2,0,0,0,0],⟨1,0,1,1,true⟩),
    ([17,0,10,11,0,0,0,0],⟨1,0,0,0,true⟩),
    ([17,0,10,11,0,0,0,0],⟨1,0,1,1,true⟩),
    ([17,0,10,11,9,9,9,9],⟨1,1,1,0,true⟩),
    ([17,9,10,2,0,0,0,0],⟨1,0,0,0,true⟩),
    ([17,9,10,2,0,0,0,0],⟨1,0,1,1,true⟩),
    ([17,9,10,11,0,0,0,0],⟨1,0,0,0,true⟩),
    ([17,9,10,11,0,0,0,0],⟨1,0,1,1,true⟩),
    ([17,9,10,11,9,9,9,9],⟨1,1,1,0,true⟩)
  ]

private def leftRows (b : Nat) : List (List Nat × State) :=
  if b = 0 then leftRows0 else leftRows1

private def rightRows0 : List (List Nat × State) :=
  [
    ([10,11,0,4,4],⟨0,0,0,-1,true⟩)
  ]

private def rightRows1 : List (List Nat × State) :=
  [
    ([2,1,0,8,0],⟨1,0,0,0,true⟩),
    ([2,1,0,8,0],⟨1,0,1,1,true⟩),
    ([2,1,0,17,0],⟨1,0,0,0,true⟩),
    ([2,1,0,17,0],⟨1,0,1,1,true⟩),
    ([2,1,0,17,9],⟨1,1,1,0,true⟩),
    ([2,10,0,8,0],⟨1,0,0,0,true⟩),
    ([2,10,0,8,0],⟨1,0,1,1,true⟩),
    ([2,10,0,17,0],⟨1,0,0,0,true⟩),
    ([2,10,0,17,0],⟨1,0,1,1,true⟩),
    ([2,10,0,17,9],⟨1,1,1,0,true⟩),
    ([2,10,9,17,0],⟨1,0,0,0,true⟩),
    ([2,10,9,17,0],⟨1,0,1,1,true⟩),
    ([2,10,9,17,9],⟨1,1,1,0,true⟩)
  ]

private def rightRows2 : List (List Nat × State) :=
  [
    ([11,1,0,8,0],⟨1,0,0,0,true⟩),
    ([11,1,0,8,0],⟨1,0,1,1,true⟩),
    ([11,1,0,17,0],⟨1,0,0,0,true⟩),
    ([11,1,0,17,0],⟨1,0,1,1,true⟩),
    ([11,1,0,17,9],⟨1,1,1,0,true⟩),
    ([11,10,0,8,0],⟨1,0,0,0,true⟩),
    ([11,10,0,8,0],⟨1,0,1,1,true⟩),
    ([11,10,0,17,0],⟨1,0,0,0,true⟩),
    ([11,10,0,17,0],⟨1,0,1,1,true⟩),
    ([11,10,0,17,9],⟨1,1,1,0,true⟩),
    ([11,10,9,17,0],⟨1,0,0,0,true⟩),
    ([11,10,9,17,0],⟨1,0,1,1,true⟩),
    ([11,10,9,17,9],⟨1,1,1,0,true⟩)
  ]

private def rightRows3 : List (List Nat × State) :=
  [
    ([11,1,0,8,0],⟨1,0,0,0,true⟩),
    ([11,1,0,8,0],⟨1,0,1,1,true⟩),
    ([11,1,0,17,0],⟨1,0,0,0,true⟩),
    ([11,1,0,17,0],⟨1,0,1,1,true⟩),
    ([11,1,0,17,9],⟨1,1,1,0,true⟩),
    ([11,10,0,8,0],⟨1,0,0,0,true⟩),
    ([11,10,0,8,0],⟨1,0,1,1,true⟩),
    ([11,10,0,17,0],⟨1,0,0,0,true⟩),
    ([11,10,0,17,0],⟨1,0,1,1,true⟩),
    ([11,10,0,17,9],⟨1,1,1,0,true⟩),
    ([11,10,9,17,0],⟨1,0,0,0,true⟩),
    ([11,10,9,17,0],⟨1,0,1,1,true⟩),
    ([11,10,9,17,9],⟨1,1,1,0,true⟩)
  ]

private def rightRows (s : State) : List (List Nat × State) :=
  if s = port0 then rightRows0 else
  if s = port1 then rightRows1 else
  if s = port2 then rightRows2 else
  if s = port3 then rightRows3 else []

def zeroCaps : List (List Nat) :=
  [
    [4,4,0,11,10,9,9,9,10,11,0,4,4]
  ]

def overflowZeroCaps : List (List Nat) :=
  [
    [17,0,1,2,0,0,0,0,2,1,0,8,0],
    [17,0,1,2,0,0,0,0,2,1,0,17,0],
    [17,0,1,2,0,0,0,0,2,10,0,8,0],
    [17,0,1,2,0,0,0,0,2,10,0,17,0],
    [17,0,1,2,0,0,0,0,2,10,9,17,0],
    [17,0,1,2,0,0,0,0,11,1,0,8,0],
    [17,0,1,2,0,0,0,0,11,1,0,17,0],
    [17,0,1,2,0,0,0,0,11,10,0,8,0],
    [17,0,1,2,0,0,0,0,11,10,0,17,0],
    [17,0,1,2,0,0,0,0,11,10,9,17,0],
    [17,0,1,11,0,0,0,0,2,1,0,8,0],
    [17,0,1,11,0,0,0,0,2,1,0,17,0],
    [17,0,1,11,0,0,0,0,2,10,0,8,0],
    [17,0,1,11,0,0,0,0,2,10,0,17,0],
    [17,0,1,11,0,0,0,0,2,10,9,17,0],
    [17,0,1,11,0,0,0,0,11,1,0,8,0],
    [17,0,1,11,0,0,0,0,11,1,0,17,0],
    [17,0,1,11,0,0,0,0,11,10,0,8,0],
    [17,0,1,11,0,0,0,0,11,10,0,17,0],
    [17,0,1,11,0,0,0,0,11,10,9,17,0],
    [17,0,1,11,9,9,9,9,11,1,0,8,0],
    [17,0,1,11,9,9,9,9,11,1,0,17,0],
    [17,0,1,11,9,9,9,9,11,10,0,8,0],
    [17,0,1,11,9,9,9,9,11,10,0,17,0],
    [17,0,1,11,9,9,9,9,11,10,9,17,0],
    [17,0,10,2,0,0,0,0,2,1,0,8,0],
    [17,0,10,2,0,0,0,0,2,1,0,17,0],
    [17,0,10,2,0,0,0,0,2,10,0,8,0],
    [17,0,10,2,0,0,0,0,2,10,0,17,0],
    [17,0,10,2,0,0,0,0,2,10,9,17,0],
    [17,0,10,2,0,0,0,0,11,1,0,8,0],
    [17,0,10,2,0,0,0,0,11,1,0,17,0],
    [17,0,10,2,0,0,0,0,11,10,0,8,0],
    [17,0,10,2,0,0,0,0,11,10,0,17,0],
    [17,0,10,2,0,0,0,0,11,10,9,17,0],
    [17,0,10,11,0,0,0,0,2,1,0,8,0],
    [17,0,10,11,0,0,0,0,2,1,0,17,0],
    [17,0,10,11,0,0,0,0,2,10,0,8,0],
    [17,0,10,11,0,0,0,0,2,10,0,17,0],
    [17,0,10,11,0,0,0,0,2,10,9,17,0],
    [17,0,10,11,0,0,0,0,11,1,0,8,0],
    [17,0,10,11,0,0,0,0,11,1,0,17,0],
    [17,0,10,11,0,0,0,0,11,10,0,8,0],
    [17,0,10,11,0,0,0,0,11,10,0,17,0],
    [17,0,10,11,0,0,0,0,11,10,9,17,0],
    [17,0,10,11,9,9,9,9,11,1,0,8,0],
    [17,0,10,11,9,9,9,9,11,1,0,17,0],
    [17,0,10,11,9,9,9,9,11,10,0,8,0],
    [17,0,10,11,9,9,9,9,11,10,0,17,0],
    [17,0,10,11,9,9,9,9,11,10,9,17,0],
    [17,9,10,2,0,0,0,0,2,1,0,8,0],
    [17,9,10,2,0,0,0,0,2,1,0,17,0],
    [17,9,10,2,0,0,0,0,2,10,0,8,0],
    [17,9,10,2,0,0,0,0,2,10,0,17,0],
    [17,9,10,2,0,0,0,0,2,10,9,17,0],
    [17,9,10,2,0,0,0,0,11,1,0,8,0],
    [17,9,10,2,0,0,0,0,11,1,0,17,0],
    [17,9,10,2,0,0,0,0,11,10,0,8,0],
    [17,9,10,2,0,0,0,0,11,10,0,17,0],
    [17,9,10,2,0,0,0,0,11,10,9,17,0],
    [17,9,10,11,0,0,0,0,2,1,0,8,0],
    [17,9,10,11,0,0,0,0,2,1,0,17,0],
    [17,9,10,11,0,0,0,0,2,10,0,8,0],
    [17,9,10,11,0,0,0,0,2,10,0,17,0],
    [17,9,10,11,0,0,0,0,2,10,9,17,0],
    [17,9,10,11,0,0,0,0,11,1,0,8,0],
    [17,9,10,11,0,0,0,0,11,1,0,17,0],
    [17,9,10,11,0,0,0,0,11,10,0,8,0],
    [17,9,10,11,0,0,0,0,11,10,0,17,0],
    [17,9,10,11,0,0,0,0,11,10,9,17,0],
    [17,9,10,11,9,9,9,9,11,1,0,8,0],
    [17,9,10,11,9,9,9,9,11,1,0,17,0],
    [17,9,10,11,9,9,9,9,11,10,0,8,0],
    [17,9,10,11,9,9,9,9,11,10,0,17,0],
    [17,9,10,11,9,9,9,9,11,10,9,17,0]
  ]

def overflowNineCaps : List (List Nat) :=
  [
    [17,0,1,2,0,0,0,0,2,1,0,17,9],
    [17,0,1,2,0,0,0,0,2,10,0,17,9],
    [17,0,1,2,0,0,0,0,2,10,9,17,9],
    [17,0,1,2,0,0,0,0,11,1,0,17,9],
    [17,0,1,2,0,0,0,0,11,10,0,17,9],
    [17,0,1,2,0,0,0,0,11,10,9,17,9],
    [17,0,1,11,0,0,0,0,2,1,0,17,9],
    [17,0,1,11,0,0,0,0,2,10,0,17,9],
    [17,0,1,11,0,0,0,0,2,10,9,17,9],
    [17,0,1,11,0,0,0,0,11,1,0,17,9],
    [17,0,1,11,0,0,0,0,11,10,0,17,9],
    [17,0,1,11,0,0,0,0,11,10,9,17,9],
    [17,0,1,11,9,9,9,9,11,1,0,17,9],
    [17,0,1,11,9,9,9,9,11,10,0,17,9],
    [17,0,1,11,9,9,9,9,11,10,9,17,9],
    [17,0,10,2,0,0,0,0,2,1,0,17,9],
    [17,0,10,2,0,0,0,0,2,10,0,17,9],
    [17,0,10,2,0,0,0,0,2,10,9,17,9],
    [17,0,10,2,0,0,0,0,11,1,0,17,9],
    [17,0,10,2,0,0,0,0,11,10,0,17,9],
    [17,0,10,2,0,0,0,0,11,10,9,17,9],
    [17,0,10,11,0,0,0,0,2,1,0,17,9],
    [17,0,10,11,0,0,0,0,2,10,0,17,9],
    [17,0,10,11,0,0,0,0,2,10,9,17,9],
    [17,0,10,11,0,0,0,0,11,1,0,17,9],
    [17,0,10,11,0,0,0,0,11,10,0,17,9],
    [17,0,10,11,0,0,0,0,11,10,9,17,9],
    [17,0,10,11,9,9,9,9,11,1,0,17,9],
    [17,0,10,11,9,9,9,9,11,10,0,17,9],
    [17,0,10,11,9,9,9,9,11,10,9,17,9],
    [17,9,10,2,0,0,0,0,2,1,0,17,9],
    [17,9,10,2,0,0,0,0,2,10,0,17,9],
    [17,9,10,2,0,0,0,0,2,10,9,17,9],
    [17,9,10,2,0,0,0,0,11,1,0,17,9],
    [17,9,10,2,0,0,0,0,11,10,0,17,9],
    [17,9,10,2,0,0,0,0,11,10,9,17,9],
    [17,9,10,11,0,0,0,0,2,1,0,17,9],
    [17,9,10,11,0,0,0,0,2,10,0,17,9],
    [17,9,10,11,0,0,0,0,2,10,9,17,9],
    [17,9,10,11,0,0,0,0,11,1,0,17,9],
    [17,9,10,11,0,0,0,0,11,10,0,17,9],
    [17,9,10,11,0,0,0,0,11,10,9,17,9],
    [17,9,10,11,9,9,9,9,11,1,0,17,9],
    [17,9,10,11,9,9,9,9,11,10,0,17,9],
    [17,9,10,11,9,9,9,9,11,10,9,17,9]
  ]

private theorem left0_checked :
    inversePrefix (initial 0) leftOutput = leftRows 0 := by
  decide +kernel

private theorem left1_checked :
    inversePrefix (initial 1) leftOutput = leftRows 1 := by
  decide +kernel

private theorem right0_checked :
    inversePrefix port0 rightOutput = rightRows port0 := by
  decide +kernel

private theorem right1_checked :
    inversePrefix port1 rightOutput = rightRows port1 := by
  decide +kernel

private theorem right2_checked :
    inversePrefix port2 rightOutput = rightRows port2 := by
  decide +kernel

private theorem right3_checked :
    inversePrefix port3 rightOutput = rightRows port3 := by
  decide +kernel

private theorem ports_checked :
    ∀ b : Fin 2, ∀ r ∈ leftRows b.val, r.2 ∈ ports := by
  decide +kernel


private theorem left_correct (b : Nat) (hb : b ≤ 1) :
    inversePrefix (initial b) leftOutput = leftRows b := by
  have h : b = 0 ∨ b = 1 := by omega
  rcases h with rfl | rfl
  · exact left0_checked
  · exact left1_checked

private theorem right_correct (s : State) (hs : s ∈ ports) :
    inversePrefix s rightOutput = rightRows s := by
  simp only [ports,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact right0_checked
  · exact right1_checked
  · exact right2_checked
  · exact right3_checked

private def combinedRows (b : Nat) : List (List Nat × State) :=
  (leftRows b).flatMap fun l =>
    (rightRows l.2).map fun r => (l.1 ++ r.1,r.2)

private theorem combined_exact (b : Nat) (hb : b ≤ 1)
    (xs : List Nat) (t : State) :
    (xs,t) ∈ combinedRows b ↔ PairPath (initial b) xs familyCap t := by
  let b' : Fin 2 := ⟨b,by omega⟩
  constructor
  · intro h
    unfold combinedRows at h
    obtain ⟨⟨front,u⟩,hleft,hmap⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨back,v⟩,hright,he⟩ := List.mem_map.mp hmap
    have hxs : front ++ back = xs := congrArg Prod.fst he
    have hv : v = t := congrArg Prod.snd he
    have hu : u ∈ ports := ports_checked b' (front,u) hleft
    have hp : PairPath (initial b) front leftOutput u :=
      inversePrefix_sound (by rw [left_correct b hb]; exact hleft)
    have hq : PairPath u back rightOutput v :=
      inversePrefix_sound (by rw [right_correct u hu]; exact hright)
    change PairPath (initial b) xs (leftOutput ++ rightOutput) t
    rw [← hxs,← hv]
    exact path_append hp hq
  · intro h
    change PairPath (initial b) xs (leftOutput ++ rightOutput) t at h
    obtain ⟨front,back,u,hxs,hleft,hright⟩ :=
      path_split_output leftOutput rightOutput h
    have hl := inversePrefix_complete hleft
    rw [left_correct b hb] at hl
    have hu : u ∈ ports := ports_checked b' (front,u) hl
    have hr := inversePrefix_complete hright
    rw [right_correct u hu] at hr
    unfold combinedRows
    apply List.mem_flatMap.mpr
    refine ⟨(front,u),hl,?_⟩
    exact List.mem_map.mpr
      ⟨(back,t),hr,congrArg (fun zs : List Nat => (zs,t)) hxs.symm⟩

private def projectedCaps (b : Nat) (t : State) : List (List Nat) :=
  ((combinedRows b).filter fun r => decide (r.2 = t)).map Prod.fst

private theorem projected_exact (b : Nat) (hb : b ≤ 1)
    (xs : List Nat) (t : State) :
    xs ∈ projectedCaps b t ↔ PairPath (initial b) xs familyCap t := by
  constructor
  · intro h
    unfold projectedCaps at h
    obtain ⟨⟨ys,u⟩,hm,he⟩ := List.mem_map.mp h
    obtain ⟨hm,ht⟩ := List.mem_filter.mp hm
    have hu : u = t := of_decide_eq_true ht
    change ys = xs at he
    subst xs
    subst t
    exact (combined_exact b hb ys u).mp (List.mem_filter.mp hm).1
  · intro h
    unfold projectedCaps
    apply List.mem_map.mpr
    refine ⟨(xs,t),?_,rfl⟩
    exact List.mem_filter.mpr
      ⟨(combined_exact b hb xs t).mpr h,decide_eq_true rfl⟩

private theorem zero_caps_checked :
    projectedCaps 0 ⟨0,0,0,-1,true⟩ = zeroCaps := by
  decide +kernel

private theorem overflow_zero_caps_checked :
    projectedCaps 1 ⟨1,0,0,0,true⟩ = overflowZeroCaps := by
  decide +kernel

private theorem overflow_nine_caps_checked :
    projectedCaps 1 ⟨1,1,1,0,true⟩ = overflowNineCaps := by
  decide +kernel

/-- Complete exact zero-overflow cap language at its actual physical endpoint. -/
theorem zero_caps_exact (xs : List Nat) :
    xs ∈ zeroCaps ↔
      PairPath (initial 0) xs [8,8,1,3,2,0,0,0,2,3,1,8,8]
        ⟨0,0,0,-1,true⟩ := by
  have h := projected_exact 0 (by decide) xs ⟨0,0,0,-1,true⟩
  rw [zero_caps_checked] at h
  exact h

/-- Complete exact overflow/zero-stock cap language, retaining its endpoint. -/
theorem overflow_zero_caps_exact (xs : List Nat) :
    xs ∈ overflowZeroCaps ↔
      PairPath (initial 1) xs [8,8,1,3,2,0,0,0,2,3,1,8,8]
        ⟨1,0,0,0,true⟩ := by
  have h := projected_exact 1 (by decide) xs ⟨1,0,0,0,true⟩
  rw [overflow_zero_caps_checked] at h
  exact h

/-- Complete exact overflow/nine-stock cap language, retaining its endpoint. -/
theorem overflow_nine_caps_exact (xs : List Nat) :
    xs ∈ overflowNineCaps ↔
      PairPath (initial 1) xs [8,8,1,3,2,0,0,0,2,3,1,8,8]
        ⟨1,1,1,0,true⟩ := by
  have h := projected_exact 1 (by decide) xs ⟨1,1,1,0,true⟩
  rw [overflow_nine_caps_checked] at h
  exact h

theorem cap_counts :
    zeroCaps.length = 1 ∧ overflowZeroCaps.length = 75 ∧
      overflowNineCaps.length = 45 := by
  decide

/-- The complete candidate word list. The three physical regimes retain
their original input center and their shared positive padding parameter. -/
def parents (k : Nat) : List Word :=
  zeroCaps.map (fun front => ⟨front ++ List.replicate k 0,some 0⟩) ++
    (overflowZeroCaps.map (fun front => ⟨front ++ List.replicate k 0,none⟩) ++
     overflowNineCaps.map (fun front => ⟨front ++ List.replicate k 9,none⟩))

/-- Exact all-positive-padding original inverse list. No empirical
completeness premise, extra history hypothesis, or selected anchor occurs. -/
theorem family_parents_exact (k : Nat) (p : Word) :
    (Ready p ∧ stepWord p = family (k+1)) ↔ p ∈ parents (k+1) := by
  rw [family_inverse_grammar]
  constructor
  · intro h
    change ∃ front : List Nat, front.length = 13 ∧
      ((PairPath (initial 0) front familyCap ⟨0,0,0,-1,true⟩ ∧
          p = ⟨front ++ List.replicate (k+1) 0,some 0⟩) ∨
       (PairPath (initial 1) front familyCap ⟨1,0,0,0,true⟩ ∧
          p = ⟨front ++ List.replicate (k+1) 0,none⟩) ∨
       (PairPath (initial 1) front familyCap ⟨1,1,1,0,true⟩ ∧
          p = ⟨front ++ List.replicate (k+1) 9,none⟩)) at h
    obtain ⟨front,_,h⟩ := h
    simp only [parents,List.mem_append,List.mem_map]
    rcases h with ⟨hp,he⟩ | ⟨hp,he⟩ | ⟨hp,he⟩
    · exact Or.inl ⟨front,(zero_caps_exact front).mpr hp,he.symm⟩
    · exact Or.inr (Or.inl
        ⟨front,(overflow_zero_caps_exact front).mpr hp,he.symm⟩)
    · exact Or.inr (Or.inr
        ⟨front,(overflow_nine_caps_exact front).mpr hp,he.symm⟩)
  · intro h
    simp only [parents,List.mem_append,List.mem_map] at h
    change ∃ front : List Nat, front.length = 13 ∧
      ((PairPath (initial 0) front familyCap ⟨0,0,0,-1,true⟩ ∧
          p = ⟨front ++ List.replicate (k+1) 0,some 0⟩) ∨
       (PairPath (initial 1) front familyCap ⟨1,0,0,0,true⟩ ∧
          p = ⟨front ++ List.replicate (k+1) 0,none⟩) ∨
       (PairPath (initial 1) front familyCap ⟨1,1,1,0,true⟩ ∧
          p = ⟨front ++ List.replicate (k+1) 9,none⟩))
    rcases h with ⟨front,hcap,he⟩ | ⟨front,hcap,he⟩ | ⟨front,hcap,he⟩
    · have hp := (zero_caps_exact front).mp hcap
      exact ⟨front,path_length hp,Or.inl ⟨hp,he.symm⟩⟩
    · have hp := (overflow_zero_caps_exact front).mp hcap
      exact ⟨front,path_length hp,Or.inr (Or.inl ⟨hp,he.symm⟩)⟩
    · have hp := (overflow_nine_caps_exact front).mp hcap
      exact ⟨front,path_length hp,Or.inr (Or.inr ⟨hp,he.symm⟩)⟩

#print axioms zero_caps_exact
#print axioms overflow_zero_caps_exact
#print axioms overflow_nine_caps_exact
#print axioms cap_counts
#print axioms family_parents_exact

end P196.OriginalCountObserver.QuietGapCompleteCaps
